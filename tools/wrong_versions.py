#!/usr/bin/env python3
"""Wrong versions of the library's definitions, tried against their examples (docs/TESTS.md). Run it by hand.

    (cd lean-library && lake test)
    python3 tools/wrong_versions.py 0_7__SlopeIntercept          # every definition in Lean_0_7__SlopeIntercept.lean
    python3 tools/wrong_versions.py 0_7__SlopeIntercept lawMap   # only this one
    python3 tools/wrong_versions.py 4_1_1__Relativity --physics  # the same in the physics package

For each definition it makes wrong versions from the definition's own text, one slip each: a number, sign, comparison or name
taken for another, two things turned round, one side of an "and" left out, a minus lost, a function not applied, a line or an
answer left out. It copies the examples that use the definition, once for each wrong version, and prints those that no example
catches. Read them one by one: some are the same function written another way, or change a line that no input reaches. The
others are gaps, and each needs an example. No check depends on it. It fails only when it couldn't do all its work: when Lean
isn't there, or stops early on a definition as it stands, which mostly means that `lake test` hasn't been run, or goes down on a
wrong version, or when a definition's own examples take too long.

What it can't tell:
- a slip it doesn't make. A review by someone who thinks up their own is still worth having.
- a definition that the examples only reach through another definition or a symbol such as `+`. The copy isn't used there, so
  those examples are set aside, and the report says how many.
- a slip in a proof. Those inside a definition stay as they are, and are left out of the copies where Lean allows it, since a
  wrong version would only break them.

A wrong version that runs on for ever takes long: each run of Lean is stopped after SECONDS and split in two. Those that never
ended, that met one of Lean's own limits, or that took Lean down in another way, are counted apart and named, since no example
had its say on them.
"""
import glob
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter, namedtuple
from concurrent.futures import ThreadPoolExecutor

import lean_packages

SECONDS = 25        # how long one run of Lean may take
COPIES = 25         # how many wrong versions go into one run
TOGETHER = max(1, (os.cpu_count() or 2) - 1)

# What stands before a definition's name, as read from the file: its attributes, `partial`, and the namespaces and sections
# around it, outermost first, each with its lines of `open`, `variable` and the like.
Definition = namedtuple("Definition", "name attributes partial signature body around line")

START = re.compile(r"((?:@\[[^\]]*\] ?)*)((?:noncomputable |protected |partial |scoped )*)(def|abbrev) ([\w.'?!]+)(.*)")
SETTING = re.compile(r"(open|variable|universe|local|set_option|omit|include|attribute \[local)\b")
OPENING, CLOSING = "([{⟨", ")]}⟩"


def definitions(source):
    """Every `def` and `abbrev` in a Lean file, with what stands around it."""
    lines = re.sub(r"/-.*?-/", lambda m: "\n" * m[0].count("\n"), source, flags=re.S).split("\n")
    around, found, only_next = [("", [])], [], ""       # only_next: the `open … in` lines that stand before a definition
    for at, line in enumerate(lines):
        end = at + 1
        while end < len(lines) and lines[end].startswith(" ") and lines[end].strip():
            end += 1
        block = [re.sub(r" *--.*", "", part) for part in lines[at:end]]
        start = START.match(line)
        if line.startswith("namespace "):
            around.append((line.split()[1], []))
        elif re.match(r"(noncomputable )?section\b", line):
            around.append(("", []))
        elif re.match(r"end\b", line):
            around.pop()
        elif SETTING.match(line) and re.search(r" in\s*$", line):
            only_next += line + "\n"
            continue
        elif SETTING.match(line):
            around[-1][1].append("\n".join(block))
        elif start:
            attributes, before, kind, name, _ = start.groups()
            if kind == "abbrev" and "reducible" not in attributes:
                attributes += "@[reducible] "
            signature, body = split_at_body("\n".join([START.match(block[0])[5]] + block[1:]))
            found.append(Definition(name, only_next + attributes, "partial " if "partial" in before else "", signature, body,
                                    [(space, list(settings)) for space, settings in around], at + 1))
        if line.strip() and not line.startswith(" "):
            only_next = ""
    return found


def split_at_body(text):
    """A definition's text after its name, cut where its body starts: at the first `:=`, `|` line or `where`."""
    depth = 0
    for k, sign in enumerate(text):
        depth += (sign in OPENING) - (sign in CLOSING)
        if depth == 0 and re.match(r":=|\n\s*\||(?<!\w)where\b", text[k:]):
            return text[:k], text[k:]
    return text, ""


# ---------------------------------------------------------------- the wrong versions

SWAPS = {"+": "-*", "-": "+", "*": "+", "/": "*", "0": "1", "1": "02", "true": ["false"], "false": ["true"], "<": "≤>", "≤": "<",
         ">": "≥<", "≥": ">", "=": "≠", "≠": "=", "==": ["!="], "!=": ["=="], "&&": ["||"], "||": ["&&"], "∧": "∨", "∨": "∧",
         "max": ["min"], "min": ["max"], "[]": ["[[]]"], ".lt": [".gt", ".eq"], ".gt": [".lt", ".eq"], ".eq": [".lt", ".gt"],
         "none": ["some []", "some #[]"]}
TOKEN = re.compile(r"\.[a-z]\w*|[^\W\d][\w'.]*|\d+|\[\]|\+\+|&&|\|\||:=|=>|->|<-|[!=]=|[-+*/<>=≤≥≠∧∨]")
ATOM = r"(?:\([^()]*(?:\([^()]*\)[^()]*)*\)|[\w'.!\[\]]+)"      # a name, or something in brackets
VALUE_ENDS = r"(?= *[),\n]|$)"
WORDS = {"fun", "some", "none", "if", "then", "else", "let", "mut", "match", "with", "for", "in", "do", "return", "true", "false"}


def wrong_versions(definition):
    """[(what is wrong, the whole body with that one slip)], each body once."""
    signature, body = definition.signature, definition.body
    found = []

    def slip(what, start, end, new):
        if any(first <= start < last for first, last in proofs):
            return
        line = body.count("\n", 0, start)
        shown = body.split("\n")[line].strip()
        found.append((f"line {line + 1}: {what}, in {shown[:90]}", body[:start] + new + body[end:]))

    def in_place_of(old, new):
        # After "for all k" with no type given, Lean learns the type of k from its uses, so the wrong version keeps one.
        return f"(insteadOf {new} {old})" if re.search("[∀∃]", body) else new

    names, proofs = names_in_scope(signature, body), spans_of_proofs(body)
    patterns = [(m.start(), m.end()) for m in re.finditer(r"^\s*\|[^\n]*?=>|[∀∃][^,\n]*,", body, re.M)]

    def only_names(m):
        return any(start <= m.start() < end for start, end in patterns)

    for m in TOKEN.finditer(body):
        if only_names(m):
            continue
        for other in SWAPS.get(m[0], ()):
            slip(f"{m[0]} → {other}", *m.span(), other)
        first, dot, rest = m[0].partition(".")
        if first in names and not re.search(r"\b(let|mut|fun|for) \(?$", body[:m.start()]):
            for other in sorted(names - {first}):
                slip(f"{m[0]} → {other}{dot}{rest}", *m.span(), in_place_of(m[0], other + dot + rest))
            for fixed in "01" if not dot else "":
                slip(f"{m[0]} fixed at {fixed}", *m.span(), in_place_of(m[0], fixed))
            if dot:
                slip(f"{m[0]} → {first}", *m.span(), first)
            if rest in ("1", "2"):
                slip(f"{m[0]} → {first}.{3 - int(rest)}", *m.span(), f"{first}.{3 - int(rest)}")
    for m in re.finditer(r"&&|\|\||∧|∨", body):
        start, end = sides(body, m)
        slip(f"the left of {m[0]} left out", start, m.end(), " ")
        slip(f"the right of {m[0]} left out", m.start(), end, " ")
    for m in re.finditer(r"(?<=[(,⟨\[])-(?=[\w(])|(?<=[=>≤<*+/] )-(?=[\w(])|(?<=(?:then|else) )-(?=[\w(])", body):
        slip("the minus lost", *m.span(), "")
    for m in each(rf"(?<![\w.])([^\W\d][\w.]*) ({ATOM}) ({ATOM}){VALUE_ENDS}", body):
        if m[1] not in WORDS and not only_names(m):
            slip(f"{m[1]} with its two turned round", *m.span(), f"{m[1]} {m[3]} {m[2]}")
            slip(f"{m[1]} gives its first", *m.span(), m[2])
            slip(f"{m[1]} gives its second", *m.span(), m[3])
    for m in each(rf"(?<![\w.])([^\W\d][\w.]*) ({ATOM}){VALUE_ENDS}", body):
        if m[1] not in WORDS and not only_names(m):
            slip(f"{m[1]} not applied", *m.span(), m[2])
    for m in each(rf"(?<=[\w)\]⟩])\.([a-z]\w*)((?: {ATOM})*){VALUE_ENDS}", body):
        slip(f".{m[1]} left out", *m.span(), "")
    for m in each(r"(?<![\w.])(\w[\w.]*) (\+\+|-|/) (\w[\w.]*)", body):
        slip("turned round", *m.span(), f"{m[3]} {m[2]} {m[1]}")
    for m in re.finditer(r"([\w.]+)\.push (\w+)", body):
        slip("only the last kept", *m.span(), f"#[{m[2]}]")
    for m in each(r"([∀∃][^,∀∃\n]*, *)([∀∃][^,∀∃\n]*, *)", body):
        if m[1][0] != m[2][0]:
            slip("the two choices turned round", *m.span(), m[2].rstrip() + " " + m[1])
    lines, starts = body.split("\n"), [0] + [m.end() for m in re.finditer("\n", body)]
    for k, line in enumerate(lines):
        if any(first <= starts[k] < last for first, last in proofs):
            continue
        if k and line.strip() and not line.strip().startswith("|") and not line.rstrip().endswith((":=", "=>", "do")):
            found.append((f"line {k + 1} left out: {line.strip()[:90]}", "\n".join(lines[:k] + lines[k + 1:])))
    arms = [m for m in re.finditer(r"^(\s*\|[^\n]*?=>)([^\n]*)", body, re.M) if m[2].strip()]
    for m in arms:
        for other in arms:
            if other[2].strip() != m[2].strip():
                slip(f"the answer of {other[1].strip()}", m.start(2), m.end(2), other[2])
    seen, once = {body}, []
    for what, wrong in found:
        if wrong not in seen:
            seen.add(wrong)
            once.append((what, wrong))
    # Two slips can read the same when a name stands more than once on a line, so those say which one they are.
    alike, met = Counter(what for what, _ in once), Counter()
    for k, (what, wrong) in enumerate(once):
        if alike[what] > 1:
            met[what] += 1
            once[k] = (f"{what} (place {met[what]} of {alike[what]})", wrong)
    return once


def spans_of_proofs(body):
    """Where each `by` starts and where its proof ends: where the lines step back, or, in brackets, at their end or at a comma."""
    spans = []
    for m in re.finditer(r"(?<![\w.])by\b", body):
        if spans and m.start() < spans[-1][1]:
            continue
        line = body[body.rfind("\n", 0, m.start()) + 1:]
        margin, end, depth = len(line) - len(line.lstrip()), m.end(), 0
        in_brackets = sum((sign in OPENING) - (sign in CLOSING) for sign in body[:m.start()]) > 0
        while end < len(body):
            sign = body[end]
            if depth == 0 and (sign in CLOSING or in_brackets and sign == ","):
                break
            depth += (sign in OPENING) - (sign in CLOSING)
            if sign == "\n" and (after := re.match(r"\n( *)\S", body[end:])) and len(after[1]) <= margin:
                break
            end += 1
        spans.append((m.start(), end))
    return spans


def each(pattern, text):
    """Every match, those inside another one too."""
    pattern, at = re.compile(pattern), 0
    while m := pattern.search(text, at):
        yield m
        at = m.start() + 1


def names_in_scope(signature, body):
    """The arguments and the names that the body gives, whichever part of it they belong to: Lean refuses the misfits."""
    groups = re.findall(r"[({]([\w' ]+?) :", signature)
    groups += re.findall(r"\blet (?:mut )?([\w']+)|\bfor (\w+) in", body)
    groups += re.findall(r"\blet \(([^()]*)\)|\bfun \(?([\w ,']+)", body)
    groups += re.findall(r"^\s*\|([^\n]*?)=>", body, re.M)
    groups += re.findall(r"[∀∃] \(?([^,:∈<>≤≥\n]*)", body)
    text = " ".join(part if isinstance(part, str) else " ".join(part) for part in groups)
    return set(re.findall(r"(?<![\w.])[^\W\d]\w*'?", text)) - WORDS - {"_"}


def sides(body, sign):
    """Where the left side of an `&&` or the like starts, and where its right side ends."""
    start, depth = sign.start(), 0
    while start > 0:
        before = body[start - 1]
        if before in OPENING and depth == 0:
            break
        depth += (before in CLOSING) - (before in OPENING)
        if depth == 0 and re.search(r"([,\n]|:=|=>|\bif|\breturn|&&|\|\||∧|∨|←)$", body[max(0, start - 7):start]):
            break
        start -= 1
    end, depth = sign.end(), 0
    while end < len(body):
        after = body[end]
        if after in CLOSING and depth == 0:
            break
        depth += (after in OPENING) - (after in CLOSING)
        if depth == 0 and re.match(r"[,\n]|then\b|&&|\|\||∧|∨", body[end:]):
            break
        end += 1
    return start, end


# ---------------------------------------------------------------- the copies, and Lean's word on them

class Examples:
    """A test file, cut into its parts, with the definition's name to be replaced by a copy's."""

    def __init__(self, text, definition):
        imports = [m.end() for m in re.finditer(r"^import [^\n]*\n", text, re.M)]
        self.imports = text[:imports[-1]] if imports else ""
        text = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", text[len(self.imports):], flags=re.S))
        self.parts = [part.rstrip() for part in re.split(r"\n(?=\S)", text) if part.strip()]
        self.definition = definition
        self.short = definition.name.split(".")[-1]
        full = ".".join([space for space, _ in definition.around if space] + [definition.name])
        full = full.split("_root_.")[-1].split(".")     # a name that opens with _root_ starts afresh
        self.ways = sorted((".".join(full[k:]) for k in range(len(full))), key=len, reverse=True)

    def renamed(self, text, new):
        """The text with the copy's short name wherever the definition is named, in full, in part or after a value's dot."""
        for way in self.ways:
            text = re.sub(rf"(?<![\w.']){re.escape(way)}(?![\w'])", way[:len(way) - len(self.short)] + new, text)

        def after_a_dot(m):
            # Fraction.add isn't the add of another type, but Hump.peak.early is the early of Hump.
            own = any(m[1].startswith(way[:-len(self.short)]) for way in self.ways if way != self.short)
            return m[0] if re.fullmatch(r"[A-Z]\w*(\.\w+)*", m[1]) and not own else f"{m[1]}.{new}"
        return re.sub(rf"((?<![\w.])[\w.]*[\w)\]⟩]|(?<=[\s(,]))\.{re.escape(self.short)}(?![\w'])", after_a_dot, text)

    def copy_of_definition(self, new, body):
        d, out = self.definition, []
        for space, settings in d.around:
            out += [f"namespace {space}" if space else "section"] + settings
        prefix = d.name[:len(d.name) - len(self.short)]
        out.append(f"{d.attributes}{d.partial}def {prefix}{new}{d.signature}{self.renamed(body, new)}")
        out += [f"end {space}" if space else "end" for space, _ in reversed(d.around)]
        return "\n".join(out) + "\n"

    def copy_of_examples(self, new, left_out):
        """[(text, the example's number or None)]: every helper, and the examples that name the definition or such a helper."""
        out, helpers = [], set()
        for number, part in enumerate(self.parts):
            copied = self.renamed(part, new)
            uses = copied != part or any(re.search(rf"(?<![\w.]){helper}(?!\w)", part) for helper in helpers)
            if part.startswith(("#guard", "example")):
                if uses and number not in left_out:
                    out.append((re.sub(r"\s*\n\s*", " ", copied), number))
                continue
            helper = re.match(r"(?:@\[[^\]]*\] )?(?:private )?(?:partial )?(?:def|abbrev|structure|inductive) (\w+)", part)
            if helper and uses:
                helpers.add(helper[1])
            out.append((copied, None))
        return out


class CantRun(Exception):
    """Lean can't run at all here, so nothing can be said about any wrong version."""


OUT_OF_TIME = f"it ran for more than {SECONDS} seconds"
TOO_DEEP = "it called itself without end"
AT_A_LIMIT = "it met one of Lean's own limits"
# In Lean's own words: the elaborator's and the interpreter's, and the kernel's (src/lean/Lean/Message.lean).
LIMIT = re.compile(r"deep recursion|[Ss]tack overflow|maximum recursion depth|maximum number of heartbeats|deterministic\)? timeout"
                   "|excessive memory consumption|out of memory")
# How a run with no end shows in a wrong version, with the words for it. Any other stop is Lean's own trouble.
ENDLESS = {OUT_OF_TIME: "ran out of time", TOO_DEEP: "called itself without end", AT_A_LIMIT: "met one of Lean's own limits"}
Report = namedtuple("Report", "lines complete")     # complete: Lean had its say on every wrong version that has an end


class Lean:
    """Runs copies through Lean. Verdicts: "holds" (no example catches it), "caught", "not Lean", "stopped" with the reason
    (Lean never came to the end), "at a limit" (it did, but gave up on the copy or on an example, and no other catches it).
    With "caught", "not Lean" and "at a limit" come the examples that failed, or Lean's words when the copy itself did."""

    def __init__(self, examples, side):
        self.examples, self.folder, self.why_stopped = examples, lean_packages.folder(side), ""

    def errors(self, text):
        """{line: message}, or None when Lean was stopped or crashed before the end."""
        end = "that was the last line"
        with tempfile.TemporaryDirectory() as folder:
            path = os.path.join(folder, "Copies.lean")
            with open(path, "w", encoding="utf-8") as h:
                h.write(text + f'#eval "{end}"\n')
            try:
                run = subprocess.run(["lean", "-DmaxErrors=100000", "-M", "4000", path], capture_output=True, text=True,
                                     cwd=self.folder, timeout=SECONDS,
                                     env=dict(os.environ, LEAN_PATH=lean_packages.lean_path()))
            except subprocess.TimeoutExpired:
                self.why_stopped = OUT_OF_TIME
                return None
            except FileNotFoundError:
                raise CantRun("There is no `lean` on the PATH (docs/SETUP.md says how to install it), so nothing was tried.")
        output = run.stdout + run.stderr
        if run.returncode not in (0, 1) or end not in output:
            first_line = next(iter(output.replace(path + ":", "").splitlines()), f"it ended with code {run.returncode}")
            self.why_stopped = TOO_DEEP if re.search("deep recursion|[Ss]tack overflow", output) else first_line
            return None
        found = {}
        for m in re.finditer(r"Copies\.lean:(\d+):\d+: error(?:\([^)]*\))?: ?([^\n]*)", output):
            if int(m[1]) not in found or LIMIT.search(found[int(m[1])]):      # a limit is only the reason if there is no other
                found[int(m[1])] = m[2]
        return found

    def verdicts(self, bodies, left_out=frozenset()):
        """{number: (verdict, detail)} for {number: body}."""
        text = self.examples.imports + ("axiom notProved {p : Prop} : p\n"
                                        "@[reducible] def insteadOf {α : Sort _} (new _old : α) : α := new\nset_option maxRecDepth 2000\n"
                                        "set_option maxHeartbeats 40000\nset_option linter.all false\n")
        places = {}
        for number, body in bodies.items():
            start = text.count("\n") + 1
            text += self.examples.copy_of_definition(f"{self.examples.short}{number}q", body)
            places[number] = (range(start, text.count("\n") + 1), {})
        for number in bodies:
            text += f"namespace Copy{number}\n"
            for part, example in self.examples.copy_of_examples(f"{self.examples.short}{number}q", left_out):
                if example is not None:
                    places[number][1][text.count("\n") + 1] = (example, part.startswith("example"))
                text += part + "\n"
            text += f"end Copy{number}\n"
        errors = self.errors(text)
        if errors is None:                  # one of them never ends or takes Lean down: find it by halves
            numbers = list(bodies)
            if len(numbers) == 1:
                return {numbers[0]: ("stopped", self.why_stopped)}
            half, out = len(numbers) // 2, {}
            for some in (numbers[:half], numbers[half:]):
                out.update(self.verdicts({number: bodies[number] for number in some}, left_out))
            return out
        out = {}
        for number, (lines, places_of_examples) in places.items():
            failed = [(example, proof, errors[line]) for line, (example, proof) in places_of_examples.items() if line in errors]
            in_copy = [errors[line] for line in lines if line in errors]
            limits = [bool(LIMIT.search(message)) for message in in_copy or [message for _, _, message in failed]]
            if in_copy:
                out[number] = ("at a limit" if all(limits) else "not Lean", in_copy)
            elif any((proof or message.startswith("Expression")) and not limit
                     for (_, proof, message), limit in zip(failed, limits)):
                out[number] = ("caught", [example for example, _, _ in failed])
            elif any(limits):
                out[number] = ("at a limit", [example for example, _, _ in failed])
            elif failed:
                out[number] = ("not Lean", [example for example, _, _ in failed])
            else:
                out[number] = ("holds", list(places_of_examples.values()))
        return out


def without_proofs(definition, lean):
    """The body with `notProved` in place of each field that is a proof, where Lean takes it."""
    body = definition.body
    for m in reversed(list(re.finditer(r"^  (\w+)\b[^\n]*:=[^\n]*(?:\n    [^\n]*|\n(?=\n))*", body, re.M))):
        shorter = body[:m.start()] + f"  {m[1]} := notProved" + body[m.end():]
        if lean.verdicts({0: shorter}, left_out=range(len(lean.examples.parts)))[0][0] == "holds":
            body = shorter
    return body


def report(definition, test, side):
    """What became of a definition's wrong versions, as lines to print."""
    title = f"{definition.name} (line {definition.line})"
    lean = Lean(Examples(test, definition), side)
    if " where" in definition.body[:8] or definition.body.startswith("where"):
        definition = definition._replace(body=without_proofs(definition, lean))
        lean = Lean(Examples(test, definition), side)
    examples = {number for _, number in lean.examples.copy_of_examples("copy", ()) if number is not None}
    if not examples:
        return Report([f"{title}: no example names it"], True)
    verdict, detail = lean.verdicts({0: definition.body})[0]
    if verdict == "stopped" and detail == OUT_OF_TIME:
        return Report([f"{title}: its own examples take more than {SECONDS} seconds, so nothing was tried"], False)
    if verdict == "stopped":
        raise CantRun(f"Lean couldn't run the examples of {title} as it stands, so nothing was tried: {detail}\n"
                      "Run `lake test` in the package's folder first (docs/TESTS.md).")
    if verdict in ("not Lean", "at a limit") and isinstance(detail[0], str):
        return Report([f"{title}: can't be copied, so look at it by hand ({detail[0]})"], True)
    left_out = set() if verdict == "holds" else set(detail)
    if left_out >= examples:
        return Report([f"{title}: its examples can't use a copy, so look at it by hand"], True)
    wrong = wrong_versions(definition)
    verdicts = {}
    parts = max(1, -(-len(wrong) // COPIES))
    for part in range(parts):
        verdicts.update(lean.verdicts({k + 1: body for k, (_, body) in enumerate(wrong) if k % parts == part}, left_out))
    verdicts = {k: ("stopped", AT_A_LIMIT) if verdict == "at a limit" else (verdict, detail)
                for k, (verdict, detail) in verdicts.items()}
    tried = [k for k, (verdict, _) in verdicts.items() if verdict != "not Lean"]
    through = sorted(k for k, (verdict, _) in verdicts.items() if verdict == "holds")
    stopped = sorted(k for k, (verdict, _) in verdicts.items() if verdict == "stopped")
    if not tried:
        return Report([f"{title}: no wrong version of it could be made, so look at it by hand"], True)
    used = f"{len(examples) - len(left_out)} examples"
    if left_out:        # they fail on a copy of the definition as it stands, so they say nothing about a wrong one
        used += f" ({len(left_out)} more can't use a copy)"
    judged = f"{len(tried)} wrong versions: {len(tried) - len(through) - len(stopped)} caught, {len(through)} not caught"
    if stopped and len(stopped) == len(tried):
        judged = f"none of its {len(tried)} wrong versions could be judged"
    elif stopped:
        judged += f", {len(stopped)} couldn't be judged"
    lines = [f"{title}: {used}, {judged}"] + [f"    {wrong[k - 1][0]}" for k in through]
    for k in stopped:
        why = verdicts[k][1]
        lines.append(f"    {ENDLESS.get(why, f'took Lean down ({why})')}: {wrong[k - 1][0]}")
    return Report(lines, all(verdicts[k][1] in ENDLESS for k in stopped))


def main(arguments):
    side = "physics" if "--physics" in arguments else "math"
    arguments = [a for a in arguments if a != "--physics"]
    if not arguments or arguments[0].startswith("-"):
        sys.exit(__doc__)
    file_name = f"Lean_{re.sub(r'^Lean_|[.]lean$', '', arguments[0])}.lean"
    sources = glob.glob(os.path.join(lean_packages.sources(side), "**", file_name), recursive=True)
    test = os.path.join(lean_packages.folder(side), lean_packages.PACKAGES[side][1] + "Test", file_name)
    if not sources or not os.path.exists(test):
        sys.exit(f"{file_name} needs a file in the {side} library and a test file of the same name.")
    with open(sources[0], encoding="utf-8") as h:
        wanted = [d for d in definitions(h.read()) if len(arguments) == 1 or d.name in arguments[1:]]
    missing = set(arguments[1:]) - {d.name for d in wanted}
    if missing:
        sys.exit(f"{file_name} has no definition with the name {', '.join(sorted(missing))}.")
    with open(test, encoding="utf-8") as h:
        test = h.read()
    complete = True
    with ThreadPoolExecutor(TOGETHER) as pool:
        try:
            for one in pool.map(lambda definition: report(definition, test, side), wanted):
                print("\n".join(one.lines), flush=True)
                complete = complete and one.complete
        except CantRun as why:
            pool.shutdown(cancel_futures=True)
            sys.exit(str(why))
    if not complete:
        sys.exit("Not everything could be tried: see the lines above.")


if __name__ == "__main__":
    main(sys.argv[1:])
