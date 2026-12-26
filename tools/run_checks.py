#!/usr/bin/env python3
"""Run every topic's numeric checks and compare them with the saved output.

For each topics/**/checks*.py, and each script listed in tools/extra_checks.txt, this runs the
script in its own folder and fails if:
  - the script exits with an error or times out,
  - any output line reports a failure (a verdict of FAIL at the start of a line, on its own or after the check's label
    as in "K1a: FAIL", or "N failed" with N > 0),
  - the saved checks*_output.txt states a pass count ("29/29", "18 of 18", "49 passed",
    "101 PASS") and the new run does not reach the same count,
  - fewer lines report a pass than in the saved output (a check was dropped, or stopped reporting).
A run that finds no script to check fails too. A script skipped for a missing module counts as found.
Scripts with no saved output still have to run cleanly with no FAIL line.
Some scripts name their working folder as /mnt/project-files/math-theory/<topic> (to import a
helper such as topics/4__gravity/4_2_2__gr-bridges/ga.py, or to write their output). Those paths are rewritten to
the topic's folder in the repo (topics/<branch>/<page>) before the script runs, so the repo copy is what gets checked.
Numeric checks are evidence, not proofs; the Lean library is where proofs live.
With --framework (what CI runs on every push) only the framework checks listed in
tools/checks_framework.txt run: the checks of the framework itself. --research runs every other quick
script (the research-checks workflow, started by hand), and --slow-only runs the slow numeric runs
listed in tools/checks_slow.txt (the slow-checks workflow, started by hand). --quick runs framework and
research together, everything but the slow runs. Every script is in exactly one of the three runs,
except the one-time runs that record a miss, listed in tools/checks_retired.txt, which run
only when named by path. --shard K/N runs every N-th script starting at the K-th, so CI splits the
quick run across N jobs with nothing left out.
A script listed in tools/checks_needing_packages.txt with a Python module CI does not install is
reported as SKIP (not a failure) while that module can't be imported; it runs as soon as it can.
It exits 1 when a check fails and 3 when every failure is a missing Python module (CI treats both as red).
A check line listed in tools/checks_known_stale.txt (it tests a snapshot of a file that a later round
changed, such as an older theorem count in a topic's Lean file) is reported as STALE, not counted as a
failure, and lowers the saved pass count by one. Every other line still has to pass.
A check listed in tools/checks_known_misses.txt records a miss that its page reports. Its FAIL line is reported as MISS, not
counted as a failure, and the script fails as soon as that check stops missing. Every other line still has to pass, the
script has to end without an error, and its total has to be a pass count ("9/10 passed"), not a count of failures.

Usage: python3 tools/run_checks.py [--jobs N] [--timeout SECONDS] [paths...]
"""
import argparse, concurrent.futures as cf, importlib.util, os, re, subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
# A summary line may put one word before "checks" ("19 of 19 exact checks pass",
# "16 symbolic checks passed") or count identities ("16 of 16 identities hold").
_KIND = r"(?:(?:[A-Za-z-]+\s+)?(?:checks?|identities)\s+)?"
COUNT_PATTERNS = [
    re.compile(r"(\d+)\s*/\s*(\d+)\s+" + _KIND + r"(?:pass|passed|ok|hold)", re.I),
    re.compile(r"(\d+)\s+of\s+(\d+)\s+" + _KIND + r"(?:pass|passed|hold)", re.I),
    re.compile(r"(\d+)\s*/\s*(\d+)\s*$"),
    re.compile(r"^\s*(\d+)\s+of\s+(\d+)\s*$"),
    re.compile(r"(?:all\s+)?(\d+)\s+" + _KIND + r"(?:pass|passed|PASS)\b", re.I),
]
# A check's verdict opens its line, on its own ("PASS ...", "[FAIL] ...") or after the check's label ("K1a: FAIL ...").
# A label starts with a letter and holds a digit, so words before "fail" in a sentence are not taken for one.
_LABEL = r"^\s*(?:(?=[\w.-]*\d)[A-Za-z][\w.-]*[:)]?\s+)?\[?"
FAIL_LINE = re.compile(_LABEL + r"(FAIL|FAILED)\b")
PASS_VERDICT = re.compile(_LABEL + r"(PASS|PASSED|OK)\b")
WORK_PREFIX = "/mnt/project-files/math-theory/"
RUNNER = (
    "import sys\n"
    "import os, re\n"
    "path, prefix, topics = sys.argv[1], sys.argv[2], sys.argv[3]\n"
    "# Old working-folder paths name pages without their tree codes (riemann/round3); map each to\n"
    "# its folder now (topics/6__big-problems/6_1_1__riemann/6_1_1_2__round3).\n"
    "strip = lambda s: re.sub(r'^[0-9_]+__', '', s)\n"
    "where = {}\n"
    "for g in sorted(os.listdir(topics)):\n"
    "    gp = os.path.join(topics, g)\n"
    "    if not os.path.isdir(gp):\n"
    "        continue\n"
    "    for dp, dns, fns in os.walk(gp):\n"
    "        dns[:] = [d for d in dns if not d.startswith('.')]\n"
    "        rel = os.path.relpath(dp, gp)\n"
    "        if rel != '.':\n"
    "            where.setdefault('/'.join(strip(s) for s in rel.split(os.sep)), dp)\n"
    "def fix(m):\n"
    "    segs = m.group(1).split('/')\n"
    "    for i in range(len(segs), 0, -1):\n"
    "        k = '/'.join(segs[:i])\n"
    "        if k in where:\n"
    "            return where[k] + ''.join('/' + s for s in segs[i:])\n"
    "    return topics + m.group(1)\n"
    "src = open(path, encoding='utf-8').read()\n"
    "src = re.sub(re.escape(prefix) + r'([A-Za-z0-9._/-]+)', fix, src)\n"
    "src = src.replace(prefix, topics)\n"
    "sys.argv = [path]\n"
    "exec(compile(src, path, 'exec'), {'__name__': '__main__', '__file__': path})\n"
)
# Counted only on a line that doesn't itself report a pass: "PASS ... 12 fail Turán" is a pass.
FAILED_COUNT = re.compile(r"\b([1-9]\d*)\s+(?:checks?\s+)?(?:fail|failed|FAIL)\b", re.I)


def pass_count(text):
    """The last pass count stated in the text, as an int, or None."""
    best = None
    for line in text.splitlines():
        for pat in COUNT_PATTERNS:
            m = pat.search(line)
            if m:
                best = int(m.group(1))
                break
    return best


def passing_lines(text):
    """How many lines report that a check passed."""
    return sum(1 for line in text.splitlines() if PASS_VERDICT.match(line))


def verdict_on(line, check):
    """The verdict this line gives on that check, "FAIL" or "PASS", with the label before it or after it; None if it gives none."""
    c, verdict = re.escape(check), r"(FAILED|FAIL|PASSED|PASS|OK)"
    m = re.match(rf"\s*(?:{c}[:)]?\s+\[?{verdict}\b|\[?{verdict}\]?:?\s+{c}(?![\w.-]))", line)
    return m and ("FAIL" if (m[1] or m[2]).startswith("FAIL") else "PASS")


def run_one(script, timeout, stale_ids=(), cap_threads=True, known_misses=()):
    expected_file = script.with_name(script.stem + "_output.txt")
    expected = expected_file.read_text(errors="replace") if expected_file.exists() else None
    t0 = time.time()
    env = dict(os.environ, MPLBACKEND="Agg", PYTHONHASHSEED="0")
    # Checks run side by side (--jobs), so each one gets a single math-library
    # thread; otherwise numpy/scipy threads oversubscribe the cores and some
    # checks slow from seconds to past the timeout. Results are unchanged.
    # The heavy scripts in tools/checks_all_threads.txt and the run-alone scripts
    # keep every core instead (cap_threads=False).
    if cap_threads:
        for var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
            env.setdefault(var, "1")
    try:
        cmd = [sys.executable, script.name]
        if WORK_PREFIX in script.read_text(errors="replace"):
            cmd = [sys.executable, "-c", RUNNER, str(script), WORK_PREFIX, str(ROOT / "topics") + "/"]
        p = subprocess.run(cmd, cwd=script.parent, capture_output=True,
                           text=True, timeout=timeout, env=env)
    except subprocess.TimeoutExpired:
        return script, False, f"timed out after {timeout}s", time.time() - t0
    out = p.stdout + p.stderr
    dt = time.time() - t0
    problems = []
    if p.returncode != 0:
        tail = " | ".join(out.strip().splitlines()[-3:])
        problems.append(f"exit code {p.returncode}: {tail[:300]}")
    fails = [l.strip() for l in p.stdout.splitlines()
             if FAIL_LINE.match(l) or (FAILED_COUNT.search(l) and not PASS_VERDICT.match(l))]
    stale = [l for l in fails if any(verdict_on(l, i) == "FAIL" for i in stale_ids)]
    misses = [l for l in fails if any(verdict_on(l, i) == "FAIL" for i in known_misses)]
    fails = [l for l in fails if l not in stale and l not in misses]
    for check in known_misses if p.returncode == 0 else ():
        verdicts = [v for v in (verdict_on(l, check) for l in p.stdout.splitlines()) if v]
        if verdicts == ["PASS"]:
            problems.append(f"{check} no longer misses: take it off tools/checks_known_misses.txt and update its page")
        elif verdicts != ["FAIL"]:
            problems.append(f"{check} is on tools/checks_known_misses.txt, which expects one FAIL line, and it has "
                            f"{len(verdicts)} verdicts")
    if fails:
        problems.append(f"{len(fails)} failing line(s), first: {fails[0][:200]}")
    if expected is not None:
        want, got = pass_count(expected), pass_count(p.stdout)
        if want is not None:
            want -= len(stale)
        if want is not None and (got is None or got < want):
            problems.append(f"pass count {got} is below the saved {want}")
        want, got = passing_lines(expected) - len(stale), passing_lines(p.stdout)
        if got < want:
            problems.append(f"{got} lines report a pass, and the saved output has {want}")
    note = "; ".join(problems) if problems else (
        f"ok ({pass_count(p.stdout)} pass)" if pass_count(p.stdout) is not None else "ok")
    if stale:
        note += f"; STALE (known, see tools/checks_known_stale.txt): {'; '.join(l[:120] for l in stale)}"
    if misses:
        note += f"; MISS (recorded, see tools/checks_known_misses.txt): {'; '.join(l[:120] for l in misses)}"
    return script, not problems, note, dt


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 2)
    ap.add_argument("--timeout", type=int, default=900)
    group = ap.add_mutually_exclusive_group()
    group.add_argument("--quick", action="store_true",
                       help="run framework and research checks together: everything but the slow scripts in "
                            "tools/checks_slow.txt (no workflow runs this; CI runs --framework on every push)")
    group.add_argument("--slow-only", action="store_true",
                       help="run only the slow scripts in tools/checks_slow.txt (the slow-checks workflow)")
    group.add_argument("--framework", action="store_true",
                       help="run only the framework checks in tools/checks_framework.txt (what CI runs on every push)")
    group.add_argument("--research", action="store_true",
                       help="run the quick research checks: every quick script not in tools/checks_framework.txt "
                            "(the research-checks workflow, started by hand)")
    ap.add_argument("--shard", default="",
                    help="K/N: run only the K-th of N equal parts (1-based), so CI can split the run across jobs")
    ap.add_argument("--list", action="store_true", help="print the scripts this run would check, then stop")
    ap.add_argument("paths", nargs="*")
    a = ap.parse_args()
    if a.paths:
        scripts = [Path(p).resolve() for p in a.paths]
    else:
        scripts = sorted((ROOT / "topics").rglob("checks*.py"))
        extra = ROOT / "tools" / "extra_checks.txt"
        if extra.exists():
            for line in extra.read_text().splitlines():
                if line.strip() and not line.startswith("#"):
                    p = ROOT / line.strip()
                    if not p.exists():
                        sys.exit(f"tools/extra_checks.txt lists {line.strip()}, which does not exist")
                    if p not in scripts:
                        scripts.append(p)
    # One-time runs that record a miss (tools/checks_retired.txt) are not run unless named by path,
    # so CI never shows a known result as red.
    retired_file = ROOT / "tools" / "checks_retired.txt"
    if not a.paths and retired_file.exists():
        retired = set()
        for line in retired_file.read_text().splitlines():
            parts = line.split()
            if parts and not line.startswith("#"):
                p = (ROOT / parts[0]).resolve()
                if not p.exists():
                    sys.exit(f"tools/checks_retired.txt lists {parts[0]}, which does not exist")
                retired.add(p)
        scripts = [s for s in scripts if s.resolve() not in retired]
    ever_run = None if a.paths else {s.resolve() for s in scripts}
    # Slow numeric runs (tools/checks_slow.txt: path, then its time in CI) stay out of the per-push
    # run (--quick) and run in their own workflow (--slow-only), started by hand. Nothing is dropped:
    # every script is in exactly one of the two runs.
    slow = set()
    slow_file = ROOT / "tools" / "checks_slow.txt"
    if slow_file.exists():
        for line in slow_file.read_text().splitlines():
            parts = line.split()
            if parts and not line.startswith("#"):
                p = (ROOT / parts[0]).resolve()
                if not p.exists():
                    sys.exit(f"tools/checks_slow.txt lists {parts[0]}, which does not exist")
                slow.add(p)
    # Framework checks (tools/checks_framework.txt) test the framework itself and run on every push
    # (--framework); every other quick script is a research check (--research), run by hand. With the
    # slow run, every script is in exactly one of the three runs.
    framework = set()
    framework_file = ROOT / "tools" / "checks_framework.txt"
    if framework_file.exists():
        for line in framework_file.read_text().splitlines():
            parts = line.split()
            if parts and not line.startswith("#"):
                p = (ROOT / parts[0]).resolve()
                if not p.exists():
                    sys.exit(f"tools/checks_framework.txt lists {parts[0]}, which does not exist")
                if p in slow:
                    sys.exit(f"tools/checks_framework.txt lists {parts[0]}, which is in tools/checks_slow.txt")
                framework.add(p)
    if a.framework:
        known = {s.resolve() for s in scripts}
        for p in sorted(framework - known):
            sys.exit(f"tools/checks_framework.txt lists {p.relative_to(ROOT)}, which is not a check script "
                     "(name it checks*.py or add it to tools/extra_checks.txt)")
    if a.quick:
        scripts = [s for s in scripts if s.resolve() not in slow]
    elif a.slow_only:
        scripts = [s for s in scripts if s.resolve() in slow]
    elif a.framework:
        scripts = [s for s in scripts if s.resolve() in framework]
    elif a.research:
        scripts = [s for s in scripts if s.resolve() not in slow and s.resolve() not in framework]
    if a.shard:
        k, n = (int(x) for x in a.shard.split("/"))
        if not 1 <= k <= n:
            sys.exit(f"--shard {a.shard}: need 1 <= K <= N")
        # Every K-th script of the sorted list, so each part gets a spread of topics.
        scripts = [s for i, s in enumerate(sorted(scripts)) if i % n == k - 1]
    if not scripts:
        sys.exit("run_checks: no check script to run, so nothing was checked")
    if a.list:
        for s in scripts:
            print(s.relative_to(ROOT))
        return
    needs = {}
    needs_file = ROOT / "tools" / "checks_needing_packages.txt"
    if needs_file.exists():
        for line in needs_file.read_text().splitlines():
            parts = line.split()
            if parts and not line.startswith("#"):
                needs[(ROOT / parts[0]).resolve()] = parts[1]
    kept = []
    for s in scripts:
        mod = needs.get(s.resolve())
        if mod and importlib.util.find_spec(mod) is None:
            print(f"SKIP  {s.relative_to(ROOT)}  needs the Python module {mod}, which is not installed", flush=True)
        else:
            kept.append(s)
    scripts = kept
    stale_ids, known_misses = {}, {}
    for name, listed in (("checks_known_stale.txt", stale_ids), ("checks_known_misses.txt", known_misses)):
        path = ROOT / "tools" / name
        for line in path.read_text().splitlines() if path.exists() else []:
            parts = line.split()
            if parts and not line.startswith("#"):
                p = (ROOT / parts[0]).resolve()
                if not p.exists():
                    sys.exit(f"tools/{name} lists {parts[0]}, which does not exist")
                if len(parts) < 2:
                    sys.exit(f"tools/{name} lists {parts[0]} without saying which check")
                if ever_run is not None and p not in ever_run:
                    sys.exit(f"tools/{name} lists {parts[0]}, which no run includes: it is retired, or not a check script")
                listed.setdefault(p, []).append(parts[1])
    # Scripts that need most of the runner's memory (tools/checks_run_alone.txt) run after the
    # pool, one at a time, so they never share the machine with other checks.
    alone = set()
    alone_file = ROOT / "tools" / "checks_run_alone.txt"
    if alone_file.exists():
        for line in alone_file.read_text().splitlines():
            parts = line.split()
            if parts and not line.startswith("#"):
                alone.add((ROOT / parts[0]).resolve())
    # The slowest scripts (tools/checks_all_threads.txt) keep every math-library thread and get
    # twice the per-script timeout; each line is a path, then its single-thread time in CI.
    heavy = set()
    heavy_file = ROOT / "tools" / "checks_all_threads.txt"
    if heavy_file.exists():
        for line in heavy_file.read_text().splitlines():
            parts = line.split()
            if parts and not line.startswith("#"):
                p = (ROOT / parts[0]).resolve()
                if not p.exists():
                    sys.exit(f"tools/checks_all_threads.txt lists {parts[0]}, which does not exist")
                heavy.add(p)

    def run(s, by_itself=False):
        big = s.resolve() in heavy and not by_itself
        return run_one(s, a.timeout * (2 if big else 1), stale_ids.get(s.resolve(), ()),
                       cap_threads=not (big or by_itself), known_misses=known_misses.get(s.resolve(), ()))

    pooled = [s for s in scripts if s.resolve() not in alone]
    later = [s for s in scripts if s.resolve() in alone]
    results = []
    missing = {}
    missing_only = []  # failed scripts whose only trouble is a missing module

    def report(script, ok, note, dt):
        rel = script.relative_to(ROOT)
        print(f"{'PASS' if ok else 'FAIL'}  {rel}  ({dt:.0f}s)  {note}", flush=True)
        results.append(ok)
        if not ok:
            mods = re.findall(r"No module named '([A-Za-z0-9_]+)", note)
            for mod in mods:
                missing[mod] = missing.get(mod, 0) + 1
            if mods:
                missing_only.append(script)

    with cf.ThreadPoolExecutor(a.jobs) as ex:
        for r in ex.map(run, pooled):
            report(*r)
    # Run-alone scripts have the machine to themselves, so they keep every core.
    for s in later:
        report(*run(s, by_itself=True))
    bad = results.count(False)
    print(f"\n{len(results) - bad} of {len(results)} check scripts pass.")
    if missing:
        # Say plainly when failures are a missing library, not the maths (docs/SETUP.md).
        names = ", ".join(sorted(missing))
        print(f"{sum(missing.values())} of the failures are a missing Python module ({names}), not a failed check. "
              "Install the check libraries with: python3 -m pip install -r tools/requirements-checks.txt "
              "(see docs/SETUP.md).")
    # Exit 3 when every failure is a missing library: still a failure (CI installs them), but precheck.py can tell
    # "this machine lacks a library" apart from "a check broke" and say so instead of turning red.
    sys.exit(0 if not bad else 3 if len(missing_only) == bad else 1)


if __name__ == "__main__":
    main()
