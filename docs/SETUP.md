# Setting up and running the checks

This page gets a fresh machine from `git clone` to the same results CI shows. Every step here is the same one CI runs
([`.github/workflows/ci.yml`](../.github/workflows/ci.yml) and [`mathlib-build.yml`](../.github/workflows/mathlib-build.yml)),
so if CI is green and a step here fails, the problem is on the machine, not in the repo.

There are two halves, and you can set up either one alone:

- **Python** runs the numeric and symbolic checks (each topic's `checks.py`). They are evidence, not proof.
- **Lean** rebuilds the two packages where the proofs live: `lean-library/` (the mathematics) and `lean-causal-composition/`
  (the physics built on it).

Linux and macOS work as written. On Windows, use WSL, because the Lean build is a bash script.

## 1. Get the repo

```
git clone https://github.com/BrennanRPope/root-composition.git
cd root-composition
```

The clone is large (about 6,800 files), mostly figures and saved data. Every command below runs from the repo's top
folder.

## 2. Python checks

CI uses Python 3.13. Other recent versions usually work.

**Install the check libraries.** The full list CI installs is [`tools/requirements-checks.txt`](../tools/requirements-checks.txt).
A virtual environment keeps it apart from the rest of your machine:

```
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install -r tools/requirements-checks.txt
```

`.venv/` is in `.gitignore`, so it never ends up in a commit.

**If you only want the framework checks,** four packages are enough:

```
python3 -m pip install numpy scipy sympy mpmath
```

A few packages in the full list (cypari2, pyscf, python-flint) are large or need a compiler on some machines. If one
won't install, install the rest by hand. The checks that need it will fail with a "No module named …" line, and the
runner says at the end which modules were missing. Scripts listed in
[`tools/checks_needing_packages.txt`](../tools/checks_needing_packages.txt) are skipped instead of failing when their
module is missing.

**Run the framework checks** (what CI runs on every push):

```
python3 tools/run_checks.py --framework
```

The last line should read `N of N check scripts pass.`, with the same number twice Each line before it is `PASS` or `FAIL`, the script, its time,
and either its pass count or the reason it failed.

**Rerun one check.** Name its script. For example, the Boolean lattice, the theory's shape:

```
python3 tools/run_checks.py topics/0__trunk/0_1_2__boolean-lattice/checks.py
```

You should see `PASS  topics/0__trunk/0_1_2__boolean-lattice/checks.py  (0s)  ok (92 pass)` and
`1 of 1 check scripts pass.` The runner compares each run with the script's saved output (`checks_output.txt` next to
it) and fails if the pass count drops.

**Always run checks through `tools/run_checks.py`,** not with `python3 checks.py` directly. The runner starts each
script in its own folder (some import a helper that sits beside them) and compares the result with the saved output.
Older scripts that once named the author's working folder (`/mnt/project-files/math-theory/…`) now find their files
from their own folder in the repo (Dec 8, 2026), and the runner still maps that old path if one turns up.

**The other kinds of check.** Every check script is in exactly one of three runs:

| Run | Command | What it is |
|---|---|---|
| Framework | `python3 tools/run_checks.py --framework` | the 18 checks of the cube, the rungs, the dials and the circle operation, plus three light unit tests from the fluid page; CI runs them on every push |
| Research | `python3 tools/run_checks.py --research` | every other quick check; started by hand in CI |
| Slow | `python3 tools/run_checks.py --slow-only` | the long numeric runs in [`tools/checks_slow.txt`](../tools/checks_slow.txt), each over about a minute |

Before the research run, build the one data file that is too large to commit, `dist13.json` (15 MB), which
`topics/1__dials/1_1_5__new-ties/checks13.py` reads. It takes about 3 minutes, and CI does the same before its research run:

```
(cd topics/1__dials/1_1_5__new-ties && python3 dist13.py 1000000 4)
```

`--list` prints which scripts a run would check without running them, and `--jobs N` sets how many run at once.
[CI-COVERAGE.md](CI-COVERAGE.md) has the details, including the one-time runs that record a miss
(`tools/checks_retired.txt`), which run only when named by path, and the
single checks that record one (`tools/checks_known_misses.txt`), whose scripts keep running.

## 3. The Lean library

The library uses **core Lean 4 only** (no Mathlib). The exact version is pinned in
[`lean-library/lean-toolchain`](../lean-library/lean-toolchain) (today `leanprover/lean4:v4.37.0-rc1`).

**Install Lean through elan,** Lean's version manager, the same way CI does:

```
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain "$(cat lean-library/lean-toolchain)"
source "$HOME/.elan/env"
```

On macOS, `brew install elan-init` and then `elan default "$(cat lean-library/lean-toolchain)"` does the same.
Check it with `lean --version`.

**Build and check the two packages:**

```
bash lean-library/build.sh              # the mathematics, on its own
bash lean-causal-composition/build.sh   # the physics; builds the mathematics first if it isn't built yet
```

Each one runs `lake build` (Lake comes with Lean), which compiles the package into its own `build/` (which git ignores)
in the order the imports set. Only the files that changed since the last build, and the files that import them, are
compiled again (incremental builds, Dec 18, 2026): the first build takes a few minutes, a build with
nothing changed takes seconds, and a change deep in the library rebuilds what stands on it. It then runs `Check.lean`
every time, changed or not, which fails if any theorem uses `sorry` or an axiom beyond Lean's standard three, if a
library file is not imported by the package's root file, if the math package reaches anything outside itself, or if the
no-real-numbers or choice checks fail, and writes the theorem list to the package's `build/theorems.tsv`. The last lines should be `== Check`, the checks' summary lines and
then `All modules compiled.` To build from scratch, delete the package's `build/` first.

**Then the three checks CI runs after the build:**

```
python3 tools/topic_lean.py --jobs 4            # every topic's own Lean file still builds
python3 tools/assumptions.py --check            # ASSUMPTIONS.md is current; no sorry, axiom or opaque
python3 tools/theorem_lists.py --check --built # both theorem lists are current
```

`topic_lean.py` reports old drafts listed in [`tools/topic_lean_known.tsv`](../tools/topic_lean_known.tsv) as known
and fails on anything else. These three need the build first, because they read both packages' `build/`.

## 4. The Mathlib editions (optional)

Three things build against Mathlib, all on the same pinned Lean and Mathlib versions: the Mathlib version of the
library ([`lean-library-mathlib/`](../lean-library-mathlib/PORT-NOTES.md)), the Mathlib map
([`topics/9__reviews/9_1_4__mathlib-map/`](../topics/9__reviews/9_1_4__mathlib-map/README.md)) and the one topic file that imports Mathlib.
They need elan (step 3) and a few GB of disk for Mathlib's prebuilt cache.

```
cd lean-library-mathlib
lake exe cache get        # downloads Mathlib's prebuilt files instead of compiling Mathlib
lake build
lake env lean Check.lean  # axioms and sorry
python3 tools/port_notes.py
lake env lean tools/CheckNames.lean
cd ../topics/9__reviews/9_1_4__mathlib-map
lake exe cache get && lake build && lake env lean Check.lean
```

## 5. After you change something

| You changed | Run | Commit too |
|---|---|---|
| a check script or what it prints | `python3 tools/run_checks.py <path>` | its saved `*_output.txt`, and the folder's `SHA256SUMS` if it has one |
| a Lean file in either package | `bash lean-library/build.sh`, then `bash lean-causal-composition/build.sh` (the second compiles both, but each one checks only its own package and writes only its own theorem list), then the three checks in step 3 | each package's `theorems.tsv` and `THEOREMS.md`, `ASSUMPTIONS.md`, `assumptions.csv` |
| any file in a folder with a `SHA256SUMS` | `cd <folder> && sha256sum -c SHA256SUMS` | the updated `SHA256SUMS` |
| anything, as the last step before a push to a pull request | `python3 tools/precheck.py` (`--fast` for the generated files and figures only, in seconds) | whatever it changes; push when it ends "All steps passed" |

To regenerate the theorem lists and the ledger after a library change:

```
python3 tools/theorem_lists.py                      # writes each package's theorems.tsv and THEOREMS.md
python3 tools/assumptions.py                        # writes ASSUMPTIONS.md and assumptions.csv
```

[CONTRIBUTING.md](../CONTRIBUTING.md) says what a change needs beyond passing checks.

## When something goes wrong

- **`No module named …`:** a check library is missing. Install it, or the whole list in step 2.
- **`lean: command not found` or `lake: command not found`:** elan's folder isn't on your PATH. Run `source "$HOME/.elan/env"` or open a new shell.
- **elan can't download the toolchain** (some sandboxes block its download host): download the same version's
  `lean-<version>-linux.zip` from the Lean 4 release page on GitHub (`github.com/leanprover/lean4/releases`), unzip it
  and put its `bin/` folder, which holds both `lean` and `lake`, first on your PATH.
- **`assumptions.py` or `topic_lean.py` says the build is missing:** run `bash lean-causal-composition/build.sh` first (it builds both packages).
- **A check fails on a machine where CI passes:** open an issue with the [setup problem](../.github/ISSUE_TEMPLATE/setup-problem.yml)
  form, and include the failing line from `run_checks.py` and your Python version.
