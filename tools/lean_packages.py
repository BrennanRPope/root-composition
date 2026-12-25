"""The repo's two Lean packages, named in one place (Dec 25, 2026).

The mathematics (Root Composition) and the physics built on it (Causal Composition) are two Lake packages in one repo.
The physics package requires the math one; the math package never sees the physics one. Every tool that reads the Lean
libraries takes their folders and module roots from here.
"""
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# side: (folder, module root). The order matters: the physics package is built on the math one.
PACKAGES = {
    "math": ("lean-library", "FusedAlgebra"),
    "physics": ("lean-causal-composition", "CausalComposition"),
}
ROOTS = [root for _, root in PACKAGES.values()]
FOLDERS = [folder for folder, _ in PACKAGES.values()]
SIDES = os.path.join(ROOT, "docs", "sides.tsv")
# A line of imports, in every way Lean lets one be written: `import A`, `public import A`, `meta import A`, `import all A`,
# `import A import B`.
IMPORT_LINE = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s.*", re.M)
IMPORTED = re.compile(r"\bimport\s+(?:all\s+)?([\w.]+)")


def folder(side):
    return os.path.join(ROOT, PACKAGES[side][0])


def sources(side):
    """The folder holding a package's modules (lean-library/FusedAlgebra)."""
    return os.path.join(ROOT, *PACKAGES[side])


def lean_files(side=None):
    """Every library source file, as paths from the repo root, both packages or one."""
    out = []
    for s in ([side] if side else PACKAGES):
        for dirpath, _, files in os.walk(sources(s)):
            out += [os.path.relpath(os.path.join(dirpath, f), ROOT) for f in files if f.endswith(".lean")]
    return sorted(out)


def imports(text):
    """The modules that a Lean file's source imports."""
    return [m for line in IMPORT_LINE.findall(text) for m in IMPORTED.findall(line.split("--")[0])]


def lean_path():
    """What LEAN_PATH needs so that both libraries can be imported."""
    return os.pathsep.join(os.path.join(ROOT, f, "build") for f in FOLDERS)


def theorem_rows(built=False):
    """(module, theorem, axioms) for both packages, from the committed lists or from the last build's."""
    rows = []
    for f in FOLDERS:
        path = os.path.join(ROOT, f, "build", "theorems.tsv") if built else os.path.join(ROOT, f, "theorems.tsv")
        with open(path, encoding="utf-8") as h:
            for line in h:
                if line.strip():
                    parts = line.rstrip("\n").split("\t")
                    rows.append((parts[0], parts[1], parts[2] if len(parts) > 2 else ""))
    return rows


def side_rules():
    """docs/sides.tsv as {place: (side, hard, why)}."""
    rules = {}
    with open(SIDES, encoding="utf-8") as f:
        for line in f.read().splitlines()[1:]:
            if line.strip():
                place, side, hard, why = line.split("\t")
                rules[place] = (side, hard, why)
    return rules


def side_of(code, name="", rules=None):
    """The side of a tree code ('4.4.29.18') or of a Lean file on it (name 'ClockSync'): the most exact rule wins."""
    rules = rules or side_rules()
    if name and f"{code}/{name}" in rules:
        return rules[f"{code}/{name}"][0]
    while code:
        if code in rules:
            return rules[code][0]
        code = code.rpartition(".")[0]
    raise KeyError("no rule in docs/sides.tsv")


def side_of_file(path, rules=None):
    """The side a Lean file belongs to by its name, Lean_4_4_29_18__ClockSync.lean."""
    m = re.match(r"Lean_(\d+(?:_\d+)*)__(\w+)\.lean$", os.path.basename(path))
    if not m:
        raise ValueError(f"{path}: not a Lean_<code>__<Name>.lean file")
    return side_of(m.group(1).replace("_", "."), m.group(2), rules)
