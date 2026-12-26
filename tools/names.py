#!/usr/bin/env python3
"""The naming rule, checked: every Lean name in the three packages, as docs/NAMING-RULE.md says.

What you build (a function, structure or field) is named in whole words; a proof move, and any fact listed in
docs/proof-index.tsv, by a sentence of whole words; every other fact by spelling its statement. Hypotheses are named in words.

Names from before the rule sit in old_names.txt, one list per package (LISTS below). A name on its list is let through, so
only names a change adds or renames are held to the rule. The lists only shrink: without --check this script takes out
every line whose name now follows the rule or is gone, and it never adds one, except that a renamed name whose variables are
still old keeps its line for the variables. The new name itself has to follow the rule.

    python3 tools/names.py                 # take finished names off the lists, then report
    python3 tools/names.py --check         # change nothing; fail on a new name that breaks the rule or a stale list (CI)
    python3 tools/names.py --check --base REF   # and fail if a list has a line that the git commit REF doesn't account for
    python3 tools/names.py --why NAME ...  # what the rule says about these names
    python3 tools/names.py --count         # how many old names are left, by package and kind

It reads the text of the Lean files, not Lean's own parse, so it needs no build. What it can't see, such as whether the
words are the best ones or a spelling matches its statement, stays with the reviewer.
"""
import csv
import io
import os
import re
import subprocess
import sys
import tarfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import lean_packages as lp

# package: (its folder, every Lean file of which is read, tests and build checks too; its list of old names)
LISTS = {side: (folder, folder + "/tools/old_names.txt") for side, (folder, _) in lp.PACKAGES.items()}
LISTS["mathlib"] = ("lean-library-mathlib", "lean-library-mathlib/tools/old_names.txt")
NAMING = os.path.join(ROOT, "docs", "naming")
OPERATION = {"circ", "circK"}                      # the only two short names
OPENINGS = ("yield_", "view_as_", "is_")           # only a listed move opens like this
# What a symbol or a written-out expression in a statement is called inside a fact's name.
SYMBOLS = {r"◯\[": "circK", "◯(?!\\[)|✳": "circ", r"1 \+ k \* ": "slope", r"-1 / k|-\(1 / k\)|-k⁻¹": "wall"}

IDENT = r"[^\W\d][\w'!?₀-₉]*"
NAME = rf"(?:«[^»]+»|{IDENT})(?:\.(?:«[^»]+»|{IDENT}))*"
ATTRIBUTES = r"(?:@\[(?:[^\[\]]|\[[^\[\]]*\])*\]\s*)*"      # one pair of brackets inside another is seen
BEFORE = (r"^[ \t]*(?:(?:open|set_option)\b[^\n]*?\bin\s+)*" + ATTRIBUTES +
          r"(?:(?:public|meta|private|protected|noncomputable|partial|unsafe|scoped|local|nonrec)\s+)*")
HEAD = re.compile(BEFORE + rf"(theorem|lemma|def|abbrev|instance|structure|class inductive|class abbrev|class|inductive)"
                  rf"\s+(?:\(priority(?:[^()]|\([^()]*\))*\)\s*)?({NAME})", re.M)
STOP = re.compile(BEFORE +
                  r"(?:theorem|lemma|def|abbrev|structure|class|inductive|instance|example|namespace|section|end|variable|open|"
                  r"macro|macro_rules|syntax|elab|notation|infix|infixl|infixr|set_option|deriving|#\w+)\b", re.M)


def plain(text, strings=False):
    """The text without comments, and without what is inside strings unless they are asked for, line breaks kept."""
    out, i, depth, n = [], 0, 0, len(text)
    for m in re.finditer(r'/-|-/|--[^\n]*|"(?:[^"\\]|\\.)*"|\n', text):
        if m.start() < i:
            continue
        if not depth:
            out.append(text[i:m.start()])
        t = m.group()
        i = m.end()
        if t == "/-":
            depth += 1
        elif t == "-/":
            depth = max(0, depth - 1)
        elif t == "\n" or depth:
            out.append("\n" * t.count("\n"))
            if depth and t.startswith("--") and "-/" in t:      # a comment that closes on a line with --
                depth -= 1
        elif t.startswith('"'):
            out.append(t if strings else '""' + "\n" * t.count("\n"))
    return "".join(out + ([] if depth else [text[i:n]]))


def signature(body):
    """The binders and the statement: everything up to := or where or a match arm outside brackets."""
    depth = 0
    for m in re.finditer(r"[({\[⦃⟨]|[)}\]⦄⟩]|:=|\bwhere\b|\n\s*\|", body):
        t = m.group()
        if t in "({[⦃⟨":
            depth += 1
        elif t in ")}]⦄⟩":
            depth -= 1
        elif depth <= 0:
            return body[:m.start()]
    return body


def binders(sig):
    """(name, type) for every named argument, read off the brackets at the top level."""
    out, depth, start = [], 0, None
    for i, c in enumerate(sig):
        if c in "({⦃[":
            if depth == 0:
                start = (i, c)
            depth += 1
        elif c in ")}⦄]" and depth:
            depth -= 1
            if depth == 0 and start[1] != "[":
                part = sig[start[0] + 1:i]
                m = re.match(rf"\s*((?:{IDENT}|_)(?:\s+(?:{IDENT}|_))*)\s*:(?!=)(.*)", part, re.S)
                if m:
                    out += [(v, " ".join(m.group(2).split())) for v in m.group(1).split()]
        elif depth == 0 and c == ":":
            break
    return out


def declarations():
    """Every function, structure, field and fact of the three packages: dicts with side, file, line, kind, name, full, sig."""
    rows = []
    for side, (folder, _) in LISTS.items():
        top = os.path.join(ROOT, folder)
        for dirpath, dirs, files in os.walk(top):
            if dirpath == top:
                dirs[:] = [d for d in dirs if d not in (".lake", "build")]       # what a build writes
            for f in sorted(files):
                if f.endswith(".lean"):
                    path = os.path.join(dirpath, f)
                    with open(path, encoding="utf-8") as h:
                        rows += read(plain(h.read()), side, os.path.relpath(path, ROOT))
    return rows


def declarations_at(ref):
    """The same, as the git commit ref has them."""
    folders = [folder for folder, _ in LISTS.values()]
    there = subprocess.run(["git", "ls-tree", "--name-only", ref, *folders], cwd=ROOT, capture_output=True, text=True).stdout.split()
    packed = subprocess.run(["git", "archive", "--format=tar", ref, *there], cwd=ROOT, capture_output=True, check=True).stdout
    rows, side = [], {folder: s for s, (folder, _) in LISTS.items()}
    with tarfile.open(fileobj=io.BytesIO(packed)) as tar:
        for m in tar:
            if m.isfile() and m.name.endswith(".lean"):
                rows += read(plain(tar.extractfile(m).read().decode("utf-8")), side[m.name.split("/")[0]], m.name)
    return rows


def read(text, side, rel):
    rows, scopes = [], []
    marks = [(m.start(), m.group(1), m.group(2)) for m in re.finditer(rf"^(namespace|section|mutual|end)\b[ \t]*({NAME})?", text, re.M)]
    stops = [m.start() for m in STOP.finditer(text)] + [len(text)]
    at = si = 0
    for m in HEAD.finditer(text):
        while at < len(marks) and marks[at][0] < m.start():
            _, word, name = marks[at]
            if word == "end":
                if scopes:
                    scopes.pop()
            else:
                scopes.append(name if word == "namespace" else None)
            at += 1
        while stops[si] <= m.start(2):
            si += 1
        kind, name = m.groups()
        inside = ".".join(s for s in scopes if s)
        full = name[7:] if name.startswith("_root_.") else (inside + "." if inside else "") + name
        body = text[m.end():stops[si]]
        row = dict(side=side, file=rel, line=text.count("\n", 0, m.start()) + 1, name=name.split(".")[-1], full=full, sig=signature(body))
        row["kind"] = ("fact" if kind in ("theorem", "lemma") else "function" if kind in ("def", "abbrev") else
                       "instance" if kind == "instance" else "structure")
        row["ext"] = bool(re.search(r"@\[[^\]]*\bext\b", text[m.start():m.start(2)]))
        rows.append(row)
        if kind in ("structure", "class") and "where" in body:
            for f in re.finditer(rf"^[ \t]+{ATTRIBUTES}\(?((?:{IDENT})(?:[ \t]+{IDENT})*)[ \t]*((?:[({{\[][^\n]*?)?:(?![=:])[^\n]*)", body.split("where", 1)[1], re.M):
                for v in f.group(1).split():
                    rows.append(dict(row, kind="field", name=v, full=full + "." + v, sig=f.group(2)))
    return rows


def words_of(part):
    """sumOverRange -> sum, over, range; circKPower -> circK, power."""
    return [w if w in OPERATION else w.lower() for w in
            re.findall(r"circK(?![a-z])|[A-Z]?[a-z]+(?![a-z])|[A-Z]+(?![a-z])|[^\W\d_a-zA-Z]+|\d+|[₀-₉]+|['!?]+", part)]


class Rule:
    def __init__(self):
        with open(os.path.join(NAMING, "words.txt"), encoding="utf-8") as f:
            self.words = {w for ln in f if not ln.startswith("#") for w in ln.split()}
        with open(os.path.join(NAMING, "retired.tsv"), encoding="utf-8", newline="") as f:
            self.retired = {r["word"]: r["use"] for r in csv.DictReader(f, delimiter="\t")}
        with open(os.path.join(NAMING, "pieces.tsv"), encoding="utf-8", newline="") as f:
            self.pieces = {r["piece"] for r in csv.DictReader(f, delimiter="\t")}
        self.listed = set()
        with open(os.path.join(ROOT, "docs", "proof-index.tsv"), encoding="utf-8", newline="") as f:
            for r in csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE):
                self.listed |= {(r["file"], n.split(".")[-1]) for n in re.split(r"[,;\s]+", r["lean"]) if n}
        self.listed_names = {n for _, n in self.listed}
        import move_counts
        self.tests = set()      # the repo's own tests, true or false: main() fills it from what it read
        self.moves = {n.split(".")[-1] for m in move_counts.register() for n in m["counted"] + m["defs"]}

    def whole(self, part):
        """What is wrong with a name that has to be whole words, or None."""
        for w in words_of(part):
            if w in self.retired:
                return f"'{w}' is retired, use '{self.retired[w]}'"
            if w not in self.words and w not in OPERATION:
                return f"'{w}' is not on docs/naming/words.txt"
        return None

    def is_statement(self, t):
        """Whether an argument's type reads as a statement, so that the argument is a hypothesis."""
        while t.startswith("(") and t.endswith(")") and "(" not in t[1:-1]:
            t = t[1:-1].strip()
        outer = re.sub(r"\{[^{}]*\}|\([^()]*\)", " ", t)
        if re.search(r"(?<![:<])=(?!>)|≠|≤|≥|<|>|↔|∀|∃|∧|∨|¬|∣|∈|∉", outer):
            return True
        head = re.match(NAME, t)
        last = head.group().split(".")[-1] if head else ""
        return last in self.tests or bool(re.match(r"Is[A-Z]", last)) or last in ("Even", "Odd", "Perm", "Nodup", "Prime", "Coprime")

    def is_hypothesis(self, t):
        """Whether an argument of this type needs words: a statement, or a test passed in."""
        return self.is_statement(t) or bool(re.search(r"→\s*Prop$", t))

    def name(self, d):
        """What is wrong with a declaration's own name, or None."""
        n, kind = d["name"], d["kind"]
        if n.endswith("'"):
            return "ends in a prime mark, which says nothing"
        if n in self.moves:
            return self.whole(n.replace("_", " "))
        if n.startswith(OPENINGS) and kind != "field":
            return f"opens like a move ({', '.join(OPENINGS)}) but is not on the move list"
        if kind != "fact" and not (kind == "field" and "_" in n):
            if n in self.pieces and kind != "structure":        # mul, add, inv: Lean's own operation on a new type
                return None
            if "_" in n:
                return "a function or structure has no underscores (sumOverRange, not sum_over_range)"
            if kind == "instance" and not re.match("inst[A-Z]", n):
                return "a named instance opens with inst (instPairSum)"
            return self.case(d) or self.whole(n[4:] if kind == "instance" else n)
        parts = [p for p in n.split("_") if p]
        if kind == "field":
            bad = [p for p in parts if p not in self.pieces and self.whole(p)]
            return f"'{bad[0]}' is neither a word nor a piece" if bad else None
        sentence = len(parts) > 1 and not self.whole(n.replace("_", " "))
        if (d["file"], n) in self.listed:
            return None if sentence else self.whole(n.replace("_", " ")) or "a listed fact needs a sentence, not one word"
        if d["side"] == "mathlib" and sentence and n in self.listed_names:      # the same fact, under the core library's name
            return None
        said = statement_names(d) - {v for v, t in binders(d["sig"]) if not self.is_hypothesis(t)}
        bad = [p for p in parts if p not in self.pieces and p not in OPERATION & said and p not in said]
        if bad:
            return f"'{bad[0]}' is neither a piece (docs/naming/pieces.tsv) nor something its statement names"
        return None

    def case(self, d):
        """Whether a name starts with the wrong case for what it is, as far as its text says."""
        big = d["name"][0].isupper()
        if d["kind"] == "structure":
            return None if big else "a structure starts with a capital"
        if d["kind"] not in ("function", "field") or not (r := result(d["sig"])):
            return None
        test = bool(re.search(r"(?:^|→\s*)(?:Prop|Type\b.*|Sort\b.*)$", r))
        if test and not big and d["kind"] == "function":
            return "a test or a type starts with a capital"
        return f"a {d['kind']} starts with a small letter" if big and not test else None

    def variables(self, d):
        """What is wrong with the names of its arguments, or None."""
        for v, t in binders(d["sig"]):
            if v == "_":
                continue
            if self.is_hypothesis(t):
                bad = [p for p in v.split("_") if p and p not in self.pieces and self.whole(p)]
                if bad or len(v) == 1:          # 'a' is a word, but not one that says what to supply
                    return f"the hypothesis or test '{v}' needs words that say what it is"
            if v == "k" and re.fullmatch(r"Nat|ℕ|Fin .*", t) and not re.search(r"circK\s+k\b|◯\[k\]", d["sig"]):
                return "'k' is the dial; call a count i, j or n"
        return None


def result(sig):
    """The type after the colon of a function's signature, or None if it gives none."""
    depth = 0
    for i, c in enumerate(sig):
        if c in "({⦃[":
            depth += 1
        elif c in ")}⦄]":
            depth -= 1
        elif c == ":" and depth == 0:
            return " ".join(sig[i + 1:].split())
    return None


def statement_names(d):
    """The names a fact's statement mentions, as they are written inside a fact's name."""
    said = set()
    for tok in re.findall(NAME, d["sig"]):
        for p in tok.split("."):
            if len(p) > 1:
                said |= {p, p[0].lower() + p[1:]}
    for sym, n in SYMBOLS.items():
        if re.search(sym, d["sig"]):
            said.add(n)
    return said


def findings(rule, rows):
    """{(side, full name): {'name': why, 'variables': why}} for every declaration that breaks the rule."""
    out = {}
    for d in rows:
        for part in ("name", "variables"):
            why = getattr(rule, part)(d)
            if why:
                out.setdefault((d["side"], d["full"]), {}).setdefault(part, (why, d))
    return out


def tests(rows):
    """The last part of every name in the packages that stands for a statement: a definition or a structure into Prop."""
    return {d["name"] for d in rows if d["kind"] in ("function", "structure") and re.search(r"(?:^|→\s*)Prop$", result(d["sig"]) or "")}


HEADER = """# Names from before the naming rule (docs/NAMING-RULE.md), and what in them is still old: the name, the variables or both.
# This list only shrinks. tools/names.py takes a line out once its name follows the rule. A line is added only for
# a name main already had, when the check itself gets stricter, or for the old variables of a renamed name.
"""


def rename_table():
    with open(os.path.join(NAMING, "renames.tsv"), encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def renames(rows):
    """What is wrong with docs/naming/renames.tsv, the one list of old and new names."""
    here = {(d["side"], d["full"]) for d in rows}
    # Lean makes these for a structure: its constructor, and from @[ext] the facts that equal parts make equal wholes.
    here |= {(d["side"], d["full"] + made) for d in rows if d["kind"] == "structure"
             for made in ((".mk", ".ext", ".ext_iff") if d["ext"] else (".mk",))}
    math = {("physics", full) for side, full in here if side == "math"}      # physics is built on the mathematics: a name may move there
    bad, table = [], rename_table()
    later = {(r["package"], r["old"]) for r in table}
    for r in table:
        if (r["package"], r["new"]) not in here | math | later:
            bad.append(f"docs/naming/renames.tsv: {r['new']} is not in the {r['package']} package")
        if (r["package"], r["old"]) in here:
            bad.append(f"docs/naming/renames.tsv: {r['old']} is still in the {r['package']} package")
    return bad


def parse(text):
    """An old-name list as {full name: {'name', 'variables'}}."""
    return {ln.split()[0]: set(ln.split()[1].split("+")) for ln in text.splitlines() if ln.strip() and not ln.startswith("#")}


def load(side):
    path = os.path.join(ROOT, LISTS[side][1])
    if not os.path.exists(path):
        return {}
    with open(path, encoding="utf-8") as f:
        return parse(f.read())


def carry(old, side):
    """The list with every renamed name's old variables also let through under its new name. The new name itself is not."""
    out = {k: set(v) for k, v in old.items()}
    for r in rename_table():
        if r["package"] == side and r["old"] in out:
            out.setdefault(r["new"], set()).update(out[r["old"]] & {"variables"})
    return out


def twice(rows):
    """Full names that one package declares in two files. A line on a list would let both through."""
    first, bad = {}, []
    for d in rows:
        if d["kind"] != "field" and first.setdefault((d["side"], d["full"]), d["file"]) != d["file"]:
            bad.append(f"{d['file']}:{d['line']} {d['full']}: {first[d['side'], d['full']]} already declares this name")
    return bad


def grown(rule, ref):
    """Lines of the old-name lists that neither the git commit ref's lists nor its Lean files account for. A line is accounted
    for by the Lean files if the name was there already and breaks today's rule in the same way: the check got stricter."""
    known = subprocess.run(["git", "rev-parse", "--verify", "--quiet", ref + "^{commit}"], cwd=ROOT, capture_output=True)
    if known.returncode:
        return [f"--base {ref}: git knows no such commit, so the lists can't be compared"]
    bad = []
    for side, (_, rel) in LISTS.items():
        shown = subprocess.run(["git", "show", f"{ref}:{rel}"], cwd=ROOT, capture_output=True, text=True)
        if shown.returncode:        # ref is from before the lists
            continue
        base = carry(parse(shown.stdout), side)
        bad += [(side, rel, full, parts - base.get(full, set())) for full, parts in load(side).items() if parts - base.get(full, set())]
    if bad:
        rows, now = declarations_at(ref), rule.tests
        rule.tests = tests(rows)
        there = findings(rule, rows)
        rule.tests = now
        bad = [b for b in bad if b[3] - set(there.get((b[0], b[2]), ()))]
    return [f"{rel}: {full} was not on this list before" for _, rel, full, _ in bad]


def main():
    rule, rows = Rule(), declarations()
    rule.tests = tests(rows)
    if "--why" in sys.argv:
        for n in sys.argv[sys.argv.index("--why") + 1:]:
            for d in (d for d in rows if d["full"] == n or d["name"] == n):
                why = [f"{p}: {w}" for p in ("name", "variables") if (w := getattr(rule, p)(d))]
                print(f"{d['file']}:{d['line']} {d['full']} ({d['kind']}): " + ("; ".join(why) or "follows the rule"))
        return 0
    found, bad, stale = findings(rule, rows), renames(rows) + twice(rows), 0
    if "--base" in sys.argv:
        ref = sys.argv[sys.argv.index("--base") + 1:][:1]
        bad += grown(rule, ref[0]) if ref else ["--base needs a git commit to compare the lists with"]
    left = {}
    for side, (_, rel) in LISTS.items():
        old = load(side)
        now = {full: set(v) for (s, full), v in found.items() if s == side}
        let = old if "--check" in sys.argv else carry(old, side)
        keep = {full: let[full] & now.get(full, set()) for full in let}
        keep = {k: v for k, v in keep.items() if v}
        for full, parts in now.items():
            for part in sorted(parts - let.get(full, set())):
                why, d = found[side, full][part]
                bad.append(f"{d['file']}:{d['line']} {full}: {why}")
        if keep != old:
            stale += sum(old[k] != keep.get(k) for k in old)
            if "--check" not in sys.argv:
                with open(os.path.join(ROOT, rel), "w", encoding="utf-8") as f:
                    f.write(HEADER + "".join(f"{k} {'+'.join(sorted(v))}\n" for k, v in sorted(keep.items())))
        left[side] = keep
    if "--count" in sys.argv:
        kind = {(d["side"], d["full"]): d["kind"] for d in rows}
        for side, keep in left.items():
            by = {}
            for full, parts in keep.items():
                for p in parts:
                    key = kind[side, full] if p == "name" else "signature with an old variable"
                    by[key] = by.get(key, 0) + 1
            print(f"{side}: " + ", ".join(f"{k} {n}" for k, n in sorted(by.items())))
    for b in sorted(bad):
        print(b)
    if bad:
        print(f"\n{len(bad)} things to put right (docs/NAMING-RULE.md). Rename, or add a missing whole word to docs/naming/words.txt.")
    if stale and "--check" in sys.argv:
        print(f"{stale} lines of the old-name lists are finished or gone. Run python3 tools/names.py and commit the shorter lists.")
    if not bad and not (stale and "--check" in sys.argv):
        print(f"names: {len(rows)} read, every new one follows the rule; {sum(map(len, left.values()))} old ones left"
              + (f", {stale} taken off the lists" if stale else ""))
    return 1 if bad or (stale and "--check" in sys.argv) else 0


if __name__ == "__main__":
    sys.exit(main())
