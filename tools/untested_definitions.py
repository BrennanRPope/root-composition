#!/usr/bin/env python3
"""Which of the math library's definitions have no unit test yet (docs/TESTS.md).

    (cd lean-library && lake build && lake test)
    python3 tools/untested_definitions.py          # the foundation pages: every definition with no test, by file
    python3 tools/untested_definitions.py --all    # the rest of the library too, as one line per file

It reads what Lean itself recorded when it compiled the library and the tests, so nothing here names a definition and a
rename costs nothing. The foundation pages are the ones on the tree's trunk (codes that start with 0) that other files build
on, so not those under Topics/. A definition counts as tested when a file in lean-library/FusedAlgebraTest/ uses it; whether
the values are good ones is for the review. It is a report, not a gate: a gap doesn't fail.
"""
import collections
import glob
import json
import os
import subprocess
import sys

import lean_packages

LIBRARY = lean_packages.folder("math")
LISTER = os.path.join(LIBRARY, "tools", "list_definitions.lean")
INDEX_VERSION = 6  # the layout of Lean's index files that used_by_tests reads


def compiled_tests(library):
    """The index file of each test file. Goes by the test files, since the build folder keeps the index of a deleted one."""
    sources = glob.glob(os.path.join(library, "FusedAlgebraTest", "*.lean"))
    names = sorted(os.path.splitext(os.path.basename(path))[0] for path in sources)
    files = [os.path.join(library, "build", "FusedAlgebraTest", name + ".ilean") for name in names]
    missing = [name for name, path in zip(names, files) if not os.path.exists(path)]
    if missing or not files:
        sys.exit(f"Not compiled yet: {', '.join(missing) or 'any test'}. Run `lake test` in lean-library first.")
    return files


def used_by_tests(ilean_files):
    """The names used in the compiled tests, from the index Lean writes beside each compiled file for editors."""
    used = set()
    for path in ilean_files:
        with open(path, encoding="utf-8") as h:
            index = json.load(h)
            if index.get("version") != INDEX_VERSION:
                sys.exit(f"{path} has layout {index.get('version')} and this tool reads layout {INDEX_VERSION}. Lean has"
                         " changed its index files: bring used_by_tests and its test up to date.")
            entries = index["references"]  # a name, then the places it stands, over and over
            for reference, places in zip(entries[::2], entries[1::2]):
                if reference[0] == 0 and places["usages"]:  # 0: a named declaration, 1: a local variable
                    used.add(reference[-1])
    return used


def split_by_file(definitions, used):
    """{module: (tested, untested)}, names in the order they stand in the file."""
    files = collections.defaultdict(lambda: ([], []))
    for module, name, line in sorted(definitions, key=lambda d: (d[0], int(d[2]))):
        files[module][name not in used].append(name)
    return dict(files)


def is_foundation(module):
    parts = module.split(".")
    return parts[-1].startswith("Lean_0_") and "Topics" not in parts


def definitions():
    env = dict(os.environ, LEAN_PATH=lean_packages.lean_path())
    run = subprocess.run(["lean", LISTER], cwd=LIBRARY, env=env, capture_output=True, text=True)
    if run.returncode:
        sys.exit("Could not list the definitions. Build the library first.\n" + run.stdout + run.stderr)
    return [line.split("\t") for line in run.stdout.splitlines()]


def main():
    used = used_by_tests(compiled_tests(LIBRARY))
    files = split_by_file(definitions(), used)
    foundation = {m: f for m, f in files.items() if is_foundation(m)}
    print("Definitions on the foundation pages with no unit test:")
    for module, (tested, untested) in foundation.items():
        print(f"\n{module.split('.')[-1]}: {len(tested)} tested, {len(untested)} not")
        for name in untested:
            print(f"  {name}")
    if "--all" in sys.argv:
        print("\nThe rest of the library:")
        for module, (tested, untested) in files.items():
            if module not in foundation:
                print(f"  {module.split('.')[-1]}: {len(tested)} tested, {len(untested)} not")
    for title, group in (("Foundation pages", foundation), ("Whole library", files)):
        tested, untested = (sum(len(f[i]) for f in group.values()) for i in (0, 1))
        print(f"\n{title}: {tested} tested, {untested} not.")


if __name__ == "__main__":
    main()
