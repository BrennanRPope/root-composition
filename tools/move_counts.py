#!/usr/bin/env python3
"""Use counts for the proof moves (page 9.2.5), kept current on every build.

Reads the register of moves in lean-library/FusedAlgebra/Foundations/Lean_9_2_5__MoveExamples.lean (one comment
line per move, then one checked example, so the expected syntax is on show) and counts, for each move, how often a
proof depends on it: every call of its Lean names in the .lean files of both packages, the mathematics and the physics, however the call is written (bare
where the file can see the namespace, through a full or shortened path, or through an object). Comments, strings, a
name's own declaration, tactic definitions and the register itself are left out. Names marked `def:` are listed but
not counted, since a definition shows up in every statement about it. The count reads the text, so it is a close
measure of dependence, not a parse of every proof.

The register is sorted into four lists by docs/move-labels.tsv, whose last three columns this script reads and checks:
  list       core (a fact about an expression you can build), recipe (a core move with its settings filled in),
             theorem (a named fact people look up) or tool (a general step that is not about the operation)
  about      what the move is about; for a core move, the expression: composition, chain, layers, limit or pieces
  recipe of  for a recipe, the core move it comes from

Writes:
  lean-library/FusedAlgebra/Foundations/Lean_9_2_5__MoveCounts.lean   the order try_moves follows (most used first;
                                                                      ties keep the register's order)
  the block between the moves markers in topics/9__reviews/9_2_5__proof-moves/README.md, one table per list, with each
  move's level (0 when it is built on no other move, else one more than the highest move it is built on; read off the
  Lean text)
  the Uses cell of every row in the first two tables of docs/MOVES-REVIEW.md (Promoted, Candidates)
Real proofs are the theorems and lemmas that call a move (examples, definitions and tactics left out); call sites
count every mention.
--check exits 1 if any of them is out of date (CI runs it).
"""
import csv, re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import lean_packages as lp

LIB = ROOT / "lean-library" / "FusedAlgebra"
REGISTER = LIB / "Foundations" / "Lean_9_2_5__MoveExamples.lean"
OUT_LEAN = LIB / "Foundations" / "Lean_9_2_5__MoveCounts.lean"
PAGE = ROOT / "topics" / "9__reviews" / "9_2_5__proof-moves" / "README.md"
REVIEW = ROOT / "docs" / "MOVES-REVIEW.md"
BEGIN, END = "<!-- moves:begin (written by tools/move_counts.py) -->", "<!-- moves:end -->"
LABELS = ROOT / "docs" / "move-labels.tsv"
LISTS = [
    ("core", "The core language",
     "Each one is a fact about an expression you can build, grouped by the expression. "
     "[Page 9.2.5.9](9_2_5_9__core/README.md) shows the expressions underneath."),
    ("recipe", "Recipes", "A core move with its settings filled in, kept under its own name because proofs call it."),
    ("theorem", "Named theorems and views", "Facts people look up by name, built with the language."),
    ("tool", "General tools", "Steps any proof may need. They are not about the operation, so they sit outside the core."),
]
ABOUT = ["composition", "chain", "layers", "limit", "pieces"]  # what a core move can be about, in the page's order
TACTICS = {"constructive_ac": "constructive_ac", "view_as_composition_normal_form": "(view_as_composition_normal_form <;> first | constructive_ac | grind)"}


def register():
    lines = REGISTER.read_text().splitlines()
    moves = []
    for i, ln in enumerate(lines):
        m = re.match(r"^-- move: (.+?) \| (.+?) \| (.+?) \| (.+)$", ln)
        if not m:
            continue
        name, kind, status, names = (x.strip() for x in m.groups())
        ex = []
        for nxt in lines[i + 1:]:
            if not nxt.strip():
                break
            ex.append(nxt.strip())
        names = [n.strip() for n in names.split(",")]
        moves.append(dict(name=name, kind=kind, status=status,
                          counted=[n for n in names if not n.startswith("def:")],
                          defs=[n[4:] for n in names if n.startswith("def:")],
                          example=" ".join(ex)))
    return moves


def labels(moves):
    """Each move's list, subject and (for a recipe) core move, from docs/move-labels.tsv; stops on a gap or a slip."""
    with open(LABELS, encoding="utf-8", newline="") as f:
        rows = {r["move"]: r for r in csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE)}
    bad, core = [], {n for n, r in rows.items() if r["list"] == "core"}
    for m in moves:
        r = rows.get(m["name"])
        if r is None:
            bad.append(f"no row for '{m['name']}'")
            continue
        m["list"], m["about"], m["recipe_of"] = r["list"], r["about"], r["recipe of"] or ""
        if m["list"] not in {k for k, _, _ in LISTS}:
            bad.append(f"'{m['name']}': list must be core, recipe, theorem or tool")
        if m["list"] == "core" and m["about"] not in ABOUT:
            bad.append(f"'{m['name']}': a core move is about one of {', '.join(ABOUT)}")
        if (m["list"] == "recipe") != bool(m["recipe_of"]) or (m["recipe_of"] and m["recipe_of"] not in core):
            bad.append(f"'{m['name']}': a recipe, and only a recipe, names the core move it comes from")
    if bad:
        raise SystemExit("docs/move-labels.tsv:\n  " + "\n  ".join(bad))
    return moves


def strip_comments(text):
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


HEADER = re.compile(r"^(@\[[^\]]*\]\s*)?(private\s+|protected\s+|noncomputable\s+|partial\s+)*"
                    r"(theorem|def|lemma|abbrev|instance|structure|example|macro|elab|syntax|macro_rules)\b\s*(\S*)")


def sources():
    """Every file of the two Lean packages, as (namespaces it sits in, names it opens, text without comments and strings). A move
    counts wherever a proof calls it, so every file is read, not only the ones that open the moves."""
    out = []
    for f in (ROOT / rel for side in lp.PACKAGES for rel in lp.lean_files(side)):
        if f in (REGISTER, OUT_LEAN):
            continue
        t = f.read_text()
        spaces = set(re.findall(r"^namespace (\S+)", t, re.M))
        opens = {w for ln in re.findall(r"^\s*open (?:scoped )?([^\n]*)", t, re.M) for w in ln.replace(" in", "").split()}
        out.append((spaces, opens, re.sub(r'"(?:[^"\\]|\\.)*"', '""', strip_comments(t))))
    return out


def sees(space, spaces, opens):
    """Whether a bare name from namespace `space` resolves in a file with these namespaces and opens."""
    if not space:
        return True
    if any(x == space or x.startswith(space + ".") for x in spaces):
        return True
    return any(o == space or space.endswith("." + o) for o in opens)


TOKEN = re.compile(r"(?<![\w.'])[^\W\d][\w']*(?:\.[^\W\d][\w']*)*|(?<=\))\.[^\W\d][\w']*")
_index = {}


def index(texts):
    """One pass over the files: for each last name part, every place it is called, as (file number, the prefix it was
    called through, the declaration around it, that declaration's kind); and how often each short name is declared.
    Calls inside tactic definitions (macro, elab) are left out."""
    key = id(texts)
    if key in _index:
        return _index[key]
    calls, declared = {}, {}
    for fi, (_, _, t) in enumerate(texts):
        current, kind = "", ""
        for ln in t.splitlines():
            h = HEADER.match(ln)
            if h:
                kind, nm = h.group(3), h.group(4)
                current = "<tactic>" if kind in ("macro", "elab", "syntax", "macro_rules") else nm.split(".")[-1]
                if current and current != "<tactic>" and kind != "example":
                    declared[current] = declared.get(current, 0) + 1
            if current == "<tactic>":
                continue
            for tok in TOKEN.findall(ln):
                prefix, _, short = tok.rpartition(".")
                calls.setdefault(short, []).append((fi, prefix if "." in tok else None, current, kind))
    _index[key] = calls, declared
    return _index[key]


def count(name, texts):
    """Uses of a move's Lean name, however the call is written: bare, where the file can see its namespace; through its
    full path or the end of it (`GammaTForm.yield_…` for `Moves.Limits.GammaTForm.yield_…`); or through an object, as
    `B.yield_…`, when only one declaration in the library has that short name, so nothing else can be meant. Uses inside
    the name's own declaration are left out. Returns the number of call sites and the real proofs that make them: the
    theorems and lemmas (not examples, definitions or tactics), as (file number, short name)."""
    calls, declared = index(texts)
    space, _, short = name.rpartition(".")
    n, proofs = 0, set()
    for fi, prefix, current, kind in calls.get(short, []):
        spaces, opens, _ = texts[fi]
        if current == short:
            continue
        if prefix is None:
            hit = sees(space, spaces, opens)
        elif prefix and (prefix == space or space.endswith("." + prefix)):
            hit = True
        else:  # called through an object
            hit = declared.get(short, 0) == 1
        if hit:
            n += 1
            if kind in ("theorem", "lemma"):
                proofs.add((fi, current))
    return n, proofs


def bodies(texts):
    """Every declaration's text in the files that touch the moves, by short name (a name declared twice keeps both)."""
    out = {}
    for _, _, t in texts:
        current, buf = None, []
        for ln in t.splitlines() + ["def <end>"]:
            h = HEADER.match(ln)
            if h:
                if current:
                    out[current] = out.get(current, "") + "\n".join(buf)
                nm = h.group(4).strip('"').split(".")[-1]
                current, buf = (nm if h.group(3) != "example" else None), []
            buf.append(ln)
    return out


def levels(moves, texts):
    """A move's level: 0 when nothing it is defined or proved with is another move, else one more than the highest
    move it is built on. Read off the Lean text: a move is built on another when the declarations of its names (its
    theorems, its tactic's definition, its definitions) mention one of the other's names."""
    body = bodies(texts)
    own = {m["name"]: {n.split(".")[-1] for n in m["counted"] + m["defs"]} for m in moves}
    pats = {k: re.compile(r"(?<![\w.'])(" + "|".join(re.escape(n) for n in sorted(v, key=len, reverse=True))
                          + r")(?![\w'])") for k, v in own.items()}
    deps = {}
    for m in moves:
        text = re.sub(r'"(?:[^"\\]|\\.)*"', '""', "\n".join(body.get(n, "") for n in own[m["name"]]))
        deps[m["name"]] = [o["name"] for o in moves if o["name"] != m["name"] and pats[o["name"]].search(text)]
    level, busy = {}, set()

    def lv(name):
        if name in level:
            return level[name]
        busy.add(name)
        below = [lv(d) for d in deps[name] if d not in busy]
        busy.discard(name)
        level[name] = 1 + max(below) if below else 0
        return level[name]

    for m in moves:
        m["level"] = lv(m["name"])
        m["built_on"] = sorted(deps[m["name"]], key=lambda d: (level.get(d, 0), d))
    return moves


def try_string(mv):
    if mv["status"] == "tactic" or mv["counted"][0] == "view_as_directions_by_removing_positive_scale_factors":
        t = mv["counted"][0]
        return TACTICS.get(t, f"({t} <;> grind)")
    alts = []
    for n in mv["counted"]:
        alts.append(f"(apply {n} <;> first | assumption | grind)")
        alts.append(f"(rw [{n}] <;> grind)")
    return "first | " + " | ".join(alts)


def build():
    moves = labels(register())
    texts = sources()
    for i, mv in enumerate(moves):
        counted = [count(n, texts) for n in mv["counted"]]
        mv["uses"] = sum(c for c, _ in counted)
        mv["proofs"] = sorted({p for _, ps in counted for p in ps}, key=lambda p: (p[1], p[0]))
        mv["order"] = i
    levels(moves, texts)
    ranked = sorted(moves, key=lambda m: (-m["uses"], m["order"]))
    rows = ",\n".join(f'  ({lean_str(m["name"] + " [" + m["kind"] + "]")}, {lean_str(try_string(m))}, {m["uses"]})' for m in ranked)
    lean = f'''/-
  FusedAlgebra.Foundations.Lean_9_2_5__MoveCounts: the order try_moves follows (tree 9.2.5)
  ========================================================================================

  Written by `tools/move_counts.py` from the register in `Lean_9_2_5__MoveExamples`; do not edit by hand. Each row is
  a move's name, the tactic `try_moves` runs for it, and its use count across Root Composition Language's files. Most used
  first; ties keep the register's order (the measured order for the tactics, then the rest). Every move is listed,
  including candidates with no uses yet, so a new move can be found by trying it.
-/

namespace Moves.TryMoves

/-- (move, the tactic tried for it, uses), most used first. -/
def moveTable : List (String × String × Nat) := [
{rows}]

end Moves.TryMoves
'''
    block = BEGIN + "\n\n" + "\n\n".join(tables(ranked)) + "\n\n" + END
    page = PAGE.read_text()
    if BEGIN not in page:
        raise SystemExit(f"{PAGE}: no moves block; add the two marker lines first")
    new_page = re.sub(re.escape(BEGIN) + r".*?" + re.escape(END), lambda _: block, page, flags=re.S)
    return lean, new_page, ranked, review_text(ranked)


def tables(ranked):
    """The register as four tables, one per list; the core one is ordered by what the moves are about."""
    out = []
    for key, title, says in LISTS:
        some = [m for m in ranked if m["list"] == key]
        first = "Recipe of" if key == "recipe" else "About"
        if key == "core":
            some.sort(key=lambda m: ABOUT.index(m["about"]))
        else:
            some.sort(key=lambda m: m["recipe_of"] or m["about"])
        rows = [f"| {first} | Move | Kind | Status | Real proofs | Call sites | Level | Built on | Example (the expected syntax) |",
                "|---|---|---|---|---|---|---|---|---|"]
        for m in some:
            ex = m["example"].replace("|", "\\|")
            on = ", ".join(m["built_on"]) or "the operation alone"
            rows.append(f'| {m["recipe_of"] or m["about"]} | {m["name"]} | {m["kind"]} | {m["status"]} | {len(m["proofs"])} '
                        f'| {m["uses"]} | {m["level"]} | {on} | `{ex}` |')
        out.append(f"### {title}\n\n{says}\n\n" + "\n".join(rows))
    return out


def uses_cell(m):
    names = sorted({p[1] for p in m["proofs"]})
    k = len(m["proofs"])
    cell = f'{k} real proof{"" if k == 1 else "s"}, {m["uses"]} call site{"" if m["uses"] == 1 else "s"}'
    if 0 < len(names) <= 5:
        cell += " (" + ", ".join(f"`{n}`" for n in names) + ")"
    return cell


def review_text(ranked):
    """MOVES-REVIEW.md with the Uses cell of each move's row written from the counts. Only the Promoted and
    Candidates tables; a row whose move is not in the register is left as it is. The cell is found from the right
    (Uses is fourth from the end in Promoted, third in Candidates), so a pipe in the text does not move it."""
    by_name = {m["name"]: m for m in ranked}
    out, section = [], ""
    for ln in REVIEW.read_text().split("\n"):
        if ln.startswith("## "):
            section = ln
        back = 4 if section.startswith("## Promoted") else 3 if section.startswith("## Candidates") else 0
        if back and ln.startswith("| ") and not ln.startswith("|---"):
            parts = re.split(r"(?<!\\)\|", ln)
            key = re.sub(r"\s*\((was|merges) .*$", "", parts[1].strip())
            if key in by_name:
                parts[-back] = " " + uses_cell(by_name[key]) + " "
                ln = "|".join(parts)
        out.append(ln)
    return "\n".join(out)


def lean_str(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def need_rows(ranked, text):
    """Stop, naming them, when a candidate move has no row in docs/MOVES-REVIEW.md."""
    missing = [m["name"] for m in ranked if m["status"] == "candidate" and m["name"] not in text]
    if missing:
        print("Candidate moves missing from docs/MOVES-REVIEW.md; add a row for each:", *missing, sep="\n  ")
        sys.exit(1)


def main():
    lean, page, ranked, review = build()
    if "--check" in sys.argv:
        stale = [p for p, t in ((OUT_LEAN, lean), (PAGE, page), (REVIEW, review)) if not p.exists() or p.read_text() != t]
        if stale:
            print("Move counts are out of date; run python3 tools/move_counts.py:", *map(str, stale), sep="\n  ")
            sys.exit(1)
        need_rows(ranked, REVIEW.read_text())
        print(f"Move counts current: {len(ranked)} moves.")
        return
    OUT_LEAN.write_text(lean)
    PAGE.write_text(page)
    REVIEW.write_text(review)
    used = sum(1 for m in ranked if m["uses"])
    print(f"{len(ranked)} moves, {used} used at least once; most used: "
          + ", ".join(f'{m["name"]} {m["uses"]}' for m in ranked[:5]))
    top = max(m["level"] for m in ranked)
    print("levels: " + ", ".join(f'{k}: ' + ", ".join(m["name"] for m in ranked if m["level"] == k)
                                 for k in range(top + 1)))
    need_rows(ranked, review)


if __name__ == "__main__":
    main()
