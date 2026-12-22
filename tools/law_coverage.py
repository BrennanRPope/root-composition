#!/usr/bin/env python3
"""Coverage map of the theory: which pieces of the axioms the worked examples actually exercise.

Its use (since Dec 1, 2026): to see that every piece of the theory is covered by some worked example.

It works like code coverage. Each worked example is run under a tracer (sys.setprofile) that watches the law's
calls as they happen and records which pieces of the axioms they touch, from the calls' own values:
  - a call of the operation (circ, law) at k = 0 exercises the flat dial; with an argument at -1/k it hits the wall;
    one that returns 0 from a nonzero input is a way back; the same pair in both orders is commutativity, both
    groupings of three is associativity, feeding a result back in with the same step is the law's power, writing
    a new entry from the last result and an earlier one (next = last o_k old) is the write rule, and the same
    step at two dials with every value scaled by the dials (k1 a1 = k2 a2, ...) is the units piece;
  - calls of the toolkit's named moves (law_inv, forward, the jet's D, S and solve, a line's as_line and stack,
    the two-dial law, the law on quaternions) count for the piece they implement, and stacking two lines whose
    dials (m - 1)/b differ is the two dials not commuting.
Nobody tags these by hand. What the tracer can't see (a move written inline, such as (1 + z1)(1 + z2) - 1) can be
declared in the example with a comment line "# uses: lift, units"; declared pieces are drawn lighter than traced
ones, so the two are never confused.

The worked examples it reads:
  1. the known-math gallery, 0.5 (its end-to-end tests), one column per entry;
  2. the jet solver, 7.2.9, every check in its checks*.py files, grouped by the README step that first names it;
  3. the textbook side by side, 7.2.10 (Stewart's worked examples, each solved both ways), every check traced with
     its helper module sbs.py, one column per chapter section of its checks.py;
  4. the side-by-side tables in docs/TEACHING-NOTE.md (any table whose header has "Textbook"): each row gets the
     pieces of the checks it points to ("Step 12", check ids such as "R1", a link to a page whose checks*.py is
     then traced too, or a Stewart section such as "§3.4", matched to the 7.2.10 check for that section). New
     rows are picked up on the next run; a row that points to no runnable check is listed as a gap.

Writes docs/COVERAGE.md (the gaps first), docs/coverage.csv (UTF-8 with a BOM, opens in Excel) and
docs/coverage.svg (the heat map: pieces down the side, examples across). --check regenerates them in memory,
fails if the files on disk differ, runs the tracer's own self-test and fails if the whole run takes over 10 s.

Usage: python3 tools/law_coverage.py [--check] [--selftest]
"""
import argparse, csv, contextlib, importlib.util, inspect, io, linecache, math, os, re, runpy, sys, time
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
GALLERY = ROOT / "topics/0__trunk/0_5__known-math-gallery/checks_end_to_end.py"
JETS = ROOT / "topics/7__pure-math/7_2_9__jet-solver/checks.py"
SIDE = ROOT / "topics/7__pure-math/7_2_10__textbook-side-by-side/checks.py"
TEACHING = ROOT / "docs/TEACHING-NOTE.md"
CLAIMS = ROOT / "docs/claims.csv"
OUT_MD, OUT_CSV, OUT_SVG = ROOT / "docs/COVERAGE.md", ROOT / "docs/coverage.csv", ROOT / "docs/coverage.svg"
SUITE_SECONDS = 10.0
REPO = str(ROOT) + os.sep
NEAR = 3                   # lines: calls this close together count as one statement

# The pieces of the axioms: short and theory-shaped (an idea, not a catalog). Each names the claims it stands for.
PIECES = [
    ("law", "the operation a ∘ₖ b = a + b + k·ab", "C01"),
    ("identity", "0 does nothing (the identity)", "C01"),
    ("commute", "order doesn't matter on one dial", "C01"),
    ("assoc", "grouping doesn't matter", "C01"),
    ("lift", "the lift m = 1 + k·a turns the operation into multiplying", "C02"),
    ("flat", "k = 0 is plain adding", "C03"),
    ("units", "every nonzero dial is k = 1 in other units", "C03"),
    ("wall", "the wall −1/k absorbs", "C04"),
    ("wayback", "the way back −a/(1 + k·a)", "C04"),
    ("line", "the element as the line y = mx + b, dial k = (m − 1)/b", "C05 C30"),
    ("twodials", "two dials don't commute: gap b₁b₂(k₁ − k₂)", "C06"),
    ("plane", "the two-dial rule (a + b + k·ab)/(1 − d·ab)", "C07 C10"),
    ("levels", "the operation on matrices, quaternions, tensors", "C23"),
    ("power", "repeating the operation: its power, the first rung up", "C08"),
    ("jets", "the step-k jet (ε² = k·ε) and the operation as a time step", "C33 C34 C39"),
    ("write", "the write rule next = last ∘ₖ old", "C27 C28 C29"),
]
PIECE_IDS = [p[0] for p in PIECES]

# Named moves: calling one of these (at any depth) exercises the piece.
NAMED = {
    "circ": ["law"], "law": ["law"], "chain": ["law"],
    "law_inv": ["wayback"], "inverse": ["wayback"], "inv": ["wayback"],
    "forward": ["lift", "jets"], "backward": ["lift", "wayback", "jets"], "symmetric": ["lift", "jets"],
    "as_line": ["line", "lift"], "stack": ["line"],
    "two_dial": ["plane"], "lawq": ["levels"],
    "D": ["jets"], "S": ["jets"], "solve": ["jets"], "integrate": ["jets"], "from_samples": ["jets"],
    "write": ["write"], "write_step": ["write"],
}
JET_MOVES = {"D", "S", "solve", "integrate", "from_samples", "inv"}
LAW_CALLS = {"circ", "law"}          # functions whose arguments are (a, b, k) and whose result is a ∘ₖ b


def _num(x):
    return isinstance(x, (int, float, complex, Fraction)) and not isinstance(x, bool)


def _close(x, y):
    try:
        if isinstance(x, Fraction) and isinstance(y, Fraction):
            return x == y
        return abs(x - y) <= 1e-12 * max(1.0, abs(x), abs(y))
    except TypeError:
        return False


def _key(x):
    """A hashable key for a value seen by the tracer (numbers, tuples, jets)."""
    if _num(x):
        return ("n", x)
    if isinstance(x, (tuple, list)):
        try:
            return ("t", tuple(_key(v) for v in x))
        except TypeError:
            return None
    c, k = getattr(x, "c", None), getattr(x, "k", None)
    if isinstance(c, list) and k is not None:
        return ("jet", tuple(c), k)
    return None


class Probe:
    """The tracer. hits[piece] is set once any call in the current example exercises that piece."""

    def __init__(self, example_files):
        self.files = {str(Path(f).resolve()) for f in example_files}
        self.names = {}            # code object -> resolved name (lambdas get their variable's name)
        self.pending = {}          # id(frame) -> (name, locals) for calls whose result is needed
        self.busy = False
        self.on_check = None       # callback(name) when a check(name, ok) call is seen in an example file
        self.reset()

    def reset(self):
        self.hits = set()
        self.ops = {}              # (op, k, key(x), key(y)) -> key(result), for direct law calls and jet products
        self.last = None           # (op, k, key(result), key(b)) of the previous law call, for the power
        self.history = []          # (k, key(result)) of the recent law calls, for the write rule
        self.lines = {}            # op key -> example lines it was called from

    # -- naming ------------------------------------------------------------------------------------
    def name_of(self, code):
        n = self.names.get(code)
        if n is None:
            n = code.co_name
            if n == "<lambda>":
                n = self._lambda_name(code) or n
            self.names[code] = n
        return n

    @staticmethod
    def _lambda_name(code):
        line = linecache.getline(code.co_filename, code.co_firstlineno)
        pos = [p for p in code.co_positions() if p[0] == code.co_firstlineno and p[2]]
        col = pos[0][2] if pos else len(line)
        best = None
        for m in re.finditer(r"([A-Za-z_]\w*)\s*=\s*lambda\b", line):
            if m.start() < col:
                best = m.group(1)
        return best

    # -- the hook ----------------------------------------------------------------------------------
    def hook(self, frame, event, arg):
        if self.busy or event not in ("call", "return"):
            return
        code = frame.f_code
        if not code.co_filename.startswith(REPO):     # only the repo's own moves count, not the library's
            return
        name = self.name_of(code)
        if event == "call":
            if name == "check" and self.on_check and code.co_filename in self.files and code.co_varnames:
                caller = frame.f_back
                self.on_check(frame.f_locals.get(code.co_varnames[0]), dict(frame.f_locals),
                              caller.f_lineno if caller is not None and caller.f_code.co_filename in self.files else None)
                return
            pieces = NAMED.get(name)
            if name in JET_MOVES and not code.co_filename.endswith("jets.py"):
                pieces = None                         # a local D or S (a Doppler factor, say) is not the jet's
            if pieces is None:
                if name in ("__mul__", "__rmul__") and _key(frame.f_locals.get("self")) and _key(frame.f_locals.get("self"))[0] == "jet":
                    pieces = ["jets"]
                else:
                    return
            self.hits.update(pieces)
            caller = frame.f_back
            direct = caller is not None and caller.f_code.co_filename in self.files
            if name in LAW_CALLS or name in ("forward", "backward", "law_inv", "__mul__", "__rmul__", "stack", "inv"):
                self.busy = True
                try:
                    self._on_call(name, dict(frame.f_locals), direct)
                finally:
                    self.busy = False
                line = _site(caller) if direct else None
                self.pending[id(frame)] = (name, dict(frame.f_locals), direct, line)
        else:
            rec = self.pending.pop(id(frame), None)
            if rec is not None:
                self.busy = True
                try:
                    self._on_return(*rec, arg)
                finally:
                    self.busy = False

    # -- what the values show ----------------------------------------------------------------------
    def _on_call(self, name, loc, direct):
        if name in LAW_CALLS:
            a, b, k = loc.get("a"), loc.get("b"), loc.get("k")
            if _num(k):
                if k == 0:
                    self.hits.add("flat")
                elif any(_num(v) and _close(v, -1 / k) for v in (a, b)):
                    self.hits.add("wall")
            if any(_num(v) and v == 0 for v in (a, b)):
                self.hits.add("identity")
            if any(v is not None and not _num(v) for v in (a, b)):
                self.hits.add("levels")
        elif name == "stack":
            dials = []
            for line in (loc.get("f"), loc.get("g")):
                if isinstance(line, tuple) and len(line) == 2 and all(_num(v) for v in line) and line[1] != 0:
                    dials.append((line[0] - 1) / line[1])
                elif isinstance(line, tuple) and len(line) == 2 and line[1] == 0 and line[0] == 1:
                    dials.append(None)   # the do-nothing line sits on every dial
            if len(dials) == 2 and None not in dials and not _close(dials[0], dials[1]):
                self.hits.add("twodials")
        elif name in ("__mul__", "__rmul__"):
            s, o = loc.get("self"), loc.get("o")
            if getattr(s, "k", None) == 0 and _key(o) and _key(o)[0] == "jet":
                self.hits.add("flat")             # a Taylor jet: the jet at step 0, ε² = 0
            if _num(o) and o == 1 and direct:
                self.hits.add("identity")
        elif name == "inv":
            s = loc.get("self")
            try:
                if any(v == 0 for v in s.samples()):
                    self.hits.add("wall")
            except Exception:
                pass
        elif name == "law_inv":
            a, k = loc.get("a"), loc.get("k")
            if _num(a) and _num(k) and k != 0 and _close(a, -1 / k):
                self.hits.add("wall")

    def _on_return(self, name, loc, direct, line, result):
        if name in LAW_CALLS:
            a, b, k = loc.get("a"), loc.get("b"), loc.get("k")
            if _num(result) and _num(a) and result == 0 and a != 0:
                self.hits.add("wayback")
            ka, kb, kr = _key(a), _key(b), _key(result)
            if None not in (ka, kb, kr) and _num(k):
                if self.last == ("law", k, ka, kb):
                    self.hits.add("power")
                past = [r for kk, r in self.history if kk == k]
                if past and ka == past[-1] and kb in past[:-1] and ka != kb:
                    self.hits.add("write")       # next = last o_k old: a log that writes itself from its own entries
                self.history = (self.history + [(k, kr)])[-8:]
                self.last = ("law", k, kr, kb)
                self._record(("law", k, ka, kb), kr, line)
        elif name in ("forward", "backward"):
            if _num(result) and result == 0:
                self.hits.add("wall")            # a step whose slope is 0 erases: the wall
        elif name in ("__mul__", "__rmul__") and direct:
            s, o = loc.get("self"), loc.get("o")
            ks, ko, kr = _key(s), _key(o), _key(result)
            if None not in (ks, ko, kr) and ks[0] == "jet" and ko[0] == "jet":
                self._record(("mul", ks[2], ks, ko), kr, line)

    def _record(self, key, result, line):
        if line is not None:                     # only calls written in the example itself
            self.ops[key] = result
            self.lines.setdefault(key, set()).add(line)

    def _near(self, *keys):
        """Were these calls written together: from different places within a few lines of each other?"""
        sets = [self.lines.get(k, ()) for k in keys]
        return any(max(l for l, _ in c) - min(l for l, _ in c) <= NEAR and len(set(c)) > 1 for c in _product(sets))

    def finish(self):
        """Read commutativity and associativity off the recorded operations: both orders (or both groupings)
        written together in one statement of the example, on at least two different elements."""
        ops = self.ops
        by_left = {}
        for key in ops:
            op, k, x, y = key
            if x != y and (op, k, y, x) in ops and self._near(key, (op, k, y, x)):
                self.hits.add("commute")
            by_left.setdefault((op, k, x), []).append(y)
        for (op, k, a, b), ab in ops.items():
            for c in by_left.get((op, k, ab), []):
                bc = ops.get((op, k, b, c))
                keys = [(op, k, a, b), (op, k, ab, c), (op, k, b, c), (op, k, a, bc)]
                if bc is not None and keys[3] in ops and len({a, b, c}) > 1 and self._near(*keys):
                    self.hits.add("assoc")
        laws = [(key, r) for key, r in ops.items() if key[0] == "law" and _num(key[1]) and key[1] != 0
                and key[2][0] == key[3][0] == r[0] == "n"]
        for (_, k1, x1, y1), r1 in laws:          # the same step in other units: k1 a1 = k2 a2, k1 b1 = k2 b2
            for (_, k2, x2, y2), r2 in laws:
                if k1 != k2 and all(_close(k1 * u[1], k2 * v[1]) for u, v in ((x1, x2), (y1, y2), (r1, r2))) \
                        and self._near(("law", k1, x1, y1), ("law", k2, x2, y2)):
                    self.hits.add("units")
        return set(self.hits)


def _site(frame):
    """Where in its source a frame is calling from: (line, column)."""
    try:
        pos = list(frame.f_code.co_positions())[frame.f_lasti // 2]
        return (pos[0] or frame.f_lineno, pos[2] or 0)
    except (IndexError, AttributeError):
        return (frame.f_lineno, 0)


def _product(sets):
    out = [[]]
    for st in sets:
        out = [o + [v] for o in out for v in st][:64]
    return out


def declared(source):
    """Pieces an example declares with a comment line '# uses: a, b'."""
    out = set()
    for m in re.finditer(r"#\s*uses:\s*([\w ,]+)", source):
        for p in re.split(r"[ ,]+", m.group(1).strip()):
            if p:
                if p not in PIECE_IDS:
                    raise SystemExit(f"unknown piece '{p}' in a '# uses:' comment (pieces: {', '.join(PIECE_IDS)})")
                out.add(p)
    return out


@contextlib.contextmanager
def _in_folder(folder):
    old_cwd, old_path, old_mods = os.getcwd(), sys.path[:], set(sys.modules)
    os.chdir(folder)
    sys.path.insert(0, str(folder))
    try:
        yield
    finally:
        os.chdir(old_cwd)
        sys.path[:] = old_path
        for m in set(sys.modules) - old_mods:      # sibling modules (jets.py) are fresh for the next script
            del sys.modules[m]


# -- the sources ------------------------------------------------------------------------------------
def trace_gallery():
    """One example per gallery entry."""
    spec = importlib.util.spec_from_file_location("_gallery_cov", GALLERY)
    mod = importlib.util.module_from_spec(spec)
    with _in_folder(GALLERY.parent):
        spec.loader.exec_module(mod)
        out = []
        for fn in mod.ENTRIES:
            probe = Probe([GALLERY])
            sys.setprofile(probe.hook)
            try:
                fn()
            finally:
                sys.setprofile(None)
            title = fn.__doc__.split(" (field")[0]
            num, _, rest = title.partition(". ")
            out.append({"source": "gallery", "id": f"G{num}", "label": f"{num} " + _short(re.split(r" \(", rest)[0]),
                        "title": title,
                        "traced": probe.finish(), "declared": declared(inspect.getsource(fn)) - probe.finish()})
    return out


def trace_checks(path, extra_files=()):
    """Run a check script whose checks call check(name, ok); the pieces used since the previous check go to
    each check, with any '# uses:' comments written since the previous check. Returns
    [(check id, check name, traced pieces, declared pieces)] in run order."""
    path = Path(path).resolve()
    probe = Probe([path] + list(extra_files))
    rows = []

    src = path.read_text(encoding="utf-8").splitlines()
    last_line = [0]

    def flush(first, loc, line):
        first = str(first)
        cid = first.split()[0] if first.split() else first
        name = loc.get("name") if isinstance(loc.get("name"), str) and loc.get("name") != first else first
        name = name if name.startswith(cid) else f"{cid} {name}"
        decl = declared("\n".join(src[last_line[0]:line])) if line else set()
        last_line[0] = line or last_line[0]
        rows.append((cid, name, probe.finish(), decl))
        probe.reset()

    probe.on_check = flush
    with _in_folder(path.parent), contextlib.redirect_stdout(io.StringIO()):
        sys.setprofile(probe.hook)
        try:
            runpy.run_path(str(path), run_name="__coverage__")
        finally:
            sys.setprofile(None)
    return rows


def step_of_checks(readme, ids):
    """Which '### Step N' section first names each check id; a check never named takes its predecessor's."""
    step, where = None, {}
    known = set(ids)
    for line in readme.read_text(encoding="utf-8").splitlines():
        m = re.match(r"###\s+Step\s+(\d+)\s*:?\s*(.*)", line)
        if m:
            step = (int(m.group(1)), m.group(2).strip())
            continue
        if line.startswith("## "):
            step = None
        if step is None:
            continue
        for cid in re.findall(r"\b([A-Z]\d+[a-z]?)\b", line):
            if cid in known and cid not in where:
                where[cid] = step
    out, prev = {}, None
    for cid in ids:
        out[cid] = where.get(cid, prev)
        prev = out[cid]
    return out


def jet_examples(rows):
    steps = step_of_checks(JETS.parent / "README.md", [r[0] for r in rows])
    groups = {}
    for cid, name, pieces, decl in rows:
        st = steps.get(cid)
        key = st[0] if st else 0
        g = groups.setdefault(key, {"source": "jets", "id": f"J{key}", "checks": [], "traced": set(),
                                    "declared": set(),
                                    "label": f"{key} " + _short(st[1] if st else "other"),
                                    "title": f"Step {key}: {st[1]}" if st else "other"})
        g["checks"].append(cid)
        g["traced"] |= pieces
        g["declared"] |= decl
    for g in groups.values():
        g["declared"] -= g["traced"]
    return [groups[k] for k in sorted(groups)], steps


def side_examples(rows):
    """The textbook side by side (7.2.10): one column per section of its checks.py ('# --- 5, 6 Integrals ---'),
    placed by the chapter in each check's name (§3.4 -> chapter 3)."""
    heads = {}                              # chapter -> (column key, title)
    for line in SIDE.read_text(encoding="utf-8").splitlines():
        m = re.match(r"#\s*-+\s*(\d+(?:\s*,\s*\d+)*)\s+(.+?)\s*-*\s*$", line)
        if m:
            chs = [int(x) for x in re.findall(r"\d+", m.group(1))]
            for c in chs:
                heads[c] = ("–".join(map(str, (chs[0], chs[-1]))) if len(chs) > 1 else str(chs[0]), m.group(2))
    groups = {}
    for cid, name, pieces, decl in rows:
        m = re.search(r"§(\d+)\.", name)
        key, title = heads.get(int(m.group(1)), (m.group(1), "other")) if m else ("0", "other")
        g = groups.setdefault(key, {"source": "side", "id": "S" + key.split("–")[0], "checks": [], "traced": set(),
                                    "declared": set(), "label": f"§{key} " + _short(title, 18),
                                    "title": f"Stewart ch. {key}: {title}"})
        g["checks"].append(cid)
        g["traced"] |= pieces
        g["declared"] |= decl
    for g in groups.values():
        g["declared"] -= g["traced"]
    return [groups[k] for k in sorted(groups, key=lambda k: int(k.split("–")[0]))]


def _short(text, n=22):
    text = re.sub(r"[*`]", "", text)
    text = re.sub(r"[,:].*$", "", text)
    text = re.sub(r"^(the|a|an)\s+", "", text.strip(), flags=re.I)
    return text if len(text) <= n else text[: n - 1].rstrip() + "…"


def teaching_rows(jet_rows, jet_steps, side_rows, extra_cache):
    """Rows of the side-by-side tables in the teachers' note."""
    out = []
    if not TEACHING.exists():
        return out
    lines = TEACHING.read_text(encoding="utf-8").splitlines()
    i = 0
    by_id = {cid: (t, d) for cid, _, t, d in jet_rows}
    by_step = {}
    for cid, st in jet_steps.items():
        if st:
            by_step.setdefault(st[0], []).append(cid)
    while i < len(lines):
        line = lines[i]
        if line.startswith("|") and i + 1 < len(lines) and re.match(r"^\|[\s:|-]+\|$", lines[i + 1].strip()):
            head = [c.strip() for c in line.strip().strip("|").split("|")]
            low = [h.lower() for h in head]
            if any("textbook" in h for h in low):
                w = low.index("where") if "where" in low else None
                j = i + 2
                while j < len(lines) and lines[j].startswith("|"):
                    cells = [c.strip() for c in lines[j].strip().strip("|").split("|")]
                    if len(cells) == len(head):
                        row = _teaching_row(cells[0], cells[w] if w is not None else "", by_id, by_step, extra_cache)
                        if not row["backing"]:
                            _by_section(row, " ".join(cells), side_rows)
                        out.append(row)
                    j += 1
                i = j
                continue
        i += 1
    for n, row in enumerate(out, 1):
        row["id"] = f"T{n}"
    return out


def _teaching_row(label, where, by_id, by_step, extra_cache):
    traced, decl, backing = set(), set(), []

    def take(cid, t, d):
        traced.update(t)
        decl.update(d)
        backing.append(cid)

    for link in re.findall(r"\]\(([^)#]+)", where):
        target = (TEACHING.parent / link).resolve()
        folder = target if target.is_dir() else target.parent
        if folder == JETS.parent:
            continue
        for script in sorted(folder.glob("checks*.py")):
            if script not in extra_cache:
                extra_cache[script] = trace_checks(script)
            rows = extra_cache[script]
            named = [r for r in rows if re.search(rf"\b{re.escape(r[0])}\b", where)]
            for cid, _, t, d in (named or rows):
                take(f"{script.relative_to(ROOT)}:{cid}", t, d)
    for m in re.finditer(r"Steps?\s+([\d,\s and]+)", where):
        for st in re.findall(r"\d+", m.group(1)):
            for cid in by_step.get(int(st), []):
                take(cid, *by_id[cid])
    for cid in re.findall(r"\b([A-Z]\d+[a-z]?)\b", where):
        if cid in by_id and cid not in backing:
            take(cid, *by_id[cid])
    short = re.sub(r"\s*\(.*?\)", "", label)
    return {"source": "teaching", "label": _short(short), "title": label, "where": where,
            "traced": traced, "declared": decl - traced, "backing": backing}


def _by_section(row, text, side_rows):
    """A row that names a textbook section (§3.4) and nothing else is backed by the 7.2.10 check for that
    section; when a section has several, the one whose name shares the most words with the row."""
    words = lambda t: set(re.findall(r"[a-z]{3,}", t.lower()))
    for sec in re.findall(r"§(\d+\.\d+)", text):
        cands = [r for r in side_rows if re.search(rf"§{re.escape(sec)}\b", r[1])]
        if cands:
            best = max(cands, key=lambda r: len(words(r[1]) & words(text)))
            row["traced"] |= best[2]
            row["declared"] |= best[3] - row["traced"]
            row["backing"].append(f"7.2.10 {best[0]}")


# -- the run ----------------------------------------------------------------------------------------
def collect():
    t0 = time.perf_counter()
    gallery = trace_gallery()
    jet_rows = []                     # every checks*.py on the jet page, so new side-by-side checks join in
    for script in [JETS] + sorted(p for p in JETS.parent.glob("checks*.py") if p != JETS):
        jet_rows += trace_checks(script)
    jets, jet_steps = jet_examples(jet_rows)
    side_rows = trace_checks(SIDE, [SIDE.parent / "sbs.py"]) if SIDE.exists() else []
    side = side_examples(side_rows)
    teaching = teaching_rows(jet_rows, jet_steps, side_rows, {})
    examples = gallery + jets + side + teaching
    claims = list(csv.DictReader(open(CLAIMS, encoding="utf-8-sig")))
    return examples, claims, jet_rows + side_rows, jet_steps, time.perf_counter() - t0


def cell(ex, p):
    return 2 if p in ex["traced"] else 1 if p in ex["declared"] else 0


def summarise(examples, claims):
    used = {p: [ex for ex in examples if cell(ex, p)] for p in PIECE_IDS}
    traced = {p: [ex for ex in examples if cell(ex, p) == 2] for p in PIECE_IDS}
    named_by = {}
    for pid, _, cl in PIECES:
        for c in cl.split():
            named_by.setdefault(c, []).append(pid)
    status = {}
    for row in claims:
        ps = named_by.get(row["id"], [])
        hit = [p for p in ps if used[p]]
        if not ps:
            status[row["id"]] = ("beyond the core pieces", ps)
        elif len(hit) == len(ps):
            only_declared = [p for p in ps if not traced[p]]
            status[row["id"]] = ("worked" if not only_declared else "worked, partly by declaration", ps)
        elif hit:
            status[row["id"]] = ("partly worked", ps)
        else:
            status[row["id"]] = ("no worked example", ps)
    return used, traced, status


def render_csv(examples):
    buf = io.StringIO()
    w = csv.writer(buf, lineterminator="\n")
    w.writerow(["piece", "what it is", "claims", "examples using it"] + [ex["id"] + " " + ex["label"] for ex in examples])
    mark = {0: "", 1: "declared", 2: "traced"}
    for pid, name, cl in PIECES:
        n = sum(1 for ex in examples if cell(ex, pid))
        w.writerow([pid, name, cl, n] + [mark[cell(ex, pid)] for ex in examples])
    return "﻿" + buf.getvalue()


def _esc(s):
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def render_svg(examples):
    cw, ch, left, top = 18, 18, 330, 200
    groups = [("gallery", "gallery (0.5)"), ("jets", "jet solver steps (7.2.9)"),
              ("side", "Stewart (7.2.10)"), ("teaching", "teachers' note")]
    xs, x, gx = [], left, []
    for g, gname in groups:
        cols = [ex for ex in examples if ex["source"] == g]
        if not cols:
            continue
        gx.append((x, len(cols), gname))
        for ex in cols:
            xs.append((x, ex))
            x += cw
        x += 10
    width = x + 70
    height = top + ch * len(PIECES) + 80
    s = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" viewBox="0 0 {width} {height}" '
         'font-family="Helvetica, Arial, sans-serif" font-size="11">',
         f'<rect width="{width}" height="{height}" fill="#ffffff"/>',
         f'<text x="12" y="22" font-size="15" font-weight="bold" fill="#1f2328">Which pieces of the axioms the worked examples exercise</text>',
         f'<text x="12" y="40" fill="#57606a">dark: seen by the tracer as the example ran; light: declared in the example; blank: not used</text>']
    yg = top + ch * len(PIECES) + 8
    for gx0, n, gname in gx:
        s.append(f'<line x1="{gx0}" y1="{yg}" x2="{gx0 + n * cw - 2}" y2="{yg}" stroke="#8c959f"/>')
        s.append(f'<text x="{gx0 + (n * cw - 2) / 2}" y="{yg + 15}" text-anchor="middle" fill="#1f2328" '
                 f'font-weight="bold">{_esc(gname)}</text>')
    for cx, ex in xs:
        tx, ty = cx + cw / 2 + 4, top - 6
        s.append(f'<text transform="translate({tx},{ty}) rotate(-60)" fill="#1f2328">{_esc(ex["label"])}</text>')
    for r, (pid, name, cl) in enumerate(PIECES):
        y = top + r * ch
        n = sum(1 for ex in examples if cell(ex, pid))
        colour = "#cf222e" if n == 0 else "#1f2328"
        s.append(f'<text x="{left - 8}" y="{y + 13}" text-anchor="end" fill="{colour}">{_esc(name)}</text>')
        for cx, ex in xs:
            v = cell(ex, pid)
            fill = {2: "#0969da", 1: "#9cc7f5", 0: "#f6f8fa"}[v]
            s.append(f'<rect x="{cx}" y="{y}" width="{cw - 2}" height="{ch - 2}" fill="{fill}" stroke="#d0d7de" stroke-width="0.5"/>')
        s.append(f'<text x="{x - 4}" y="{y + 13}" fill="{colour}">{n}</text>')
    s.append(f'<text x="{x - 4}" y="{top - 6}" fill="#57606a">uses</text>')
    yb = top + ch * len(PIECES) + 55
    s.append(f'<text x="12" y="{yb}" fill="#57606a">Red: a piece no worked example exercises. Made by tools/law_coverage.py; '
             'the gaps are listed in docs/COVERAGE.md.</text>')
    s.append("</svg>")
    return "\n".join(s) + "\n"


def render_md(examples, claims, jet_rows, jet_steps):
    used, traced, status = summarise(examples, claims)
    n_used = sum(1 for p in PIECE_IDS if used[p])
    n_traced = sum(1 for p in PIECE_IDS if traced[p])
    unused = [p for p in PIECE_IDS if not used[p]]
    only_decl = [p for p in PIECE_IDS if used[p] and not traced[p]]
    thin = [p for p in PIECE_IDS if len(used[p]) == 1]
    name = {p[0]: p[1] for p in PIECES}
    cstat = {}
    for cid, (st, _) in status.items():
        cstat.setdefault(st, []).append(cid)
    teach = [ex for ex in examples if ex["source"] == "teaching"]
    unbacked = [ex for ex in teach if not ex["backing"]]
    L = []
    a = L.append
    a("# Coverage map: which pieces of the axioms the worked examples exercise")
    a("")
    a("> Generated by `python3 tools/law_coverage.py`; do not edit by hand. CI runs it with `--check`.")
    a("")
    a('This page shows which pieces of the theory the worked examples exercise, so a piece that none covers is easy to '
      "see. It works like code coverage: each worked example is run under a tracer that watches the operation's calls and records, from "
      "their own values, which pieces they touch. Nothing is tagged by hand except where an example says `# uses:`, "
      "and those cells are drawn lighter.")
    a("")
    a("## The numbers")
    a("")
    a(f"- **{n_used} of {len(PIECES)} pieces** are exercised by at least one worked example "
      f"({n_traced} seen by the tracer, {n_used - n_traced} only declared).")
    a(f"- **{len(examples)} columns** in the map: {sum(ex['source'] == 'gallery' for ex in examples)} gallery entries, "
      f"{sum(ex['source'] == 'jets' for ex in examples)} jet-solver steps, "
      f"{sum(len(ex['checks']) for ex in examples if ex['source'] == 'side')} Stewart side-by-side examples grouped "
      f"into {sum(ex['source'] == 'side' for ex in examples)} chapters, "
      f"{len(teach)} side-by-side rows in the teachers' note ({len(jet_rows)} checks traced in all).")
    tot = len(claims)
    wd = len(cstat.get("worked, partly by declaration", []))
    a(f"- **Claims ({tot} rows in docs/claims.csv):** {len(cstat.get('worked', [])) + wd} worked (every core piece they "
      f"rest on has an example; {wd} of them only through a declared piece), {len(cstat.get('partly worked', []))} partly, {len(cstat.get('no worked example', []))} with no "
      f"worked example, and {len(cstat.get('beyond the core pieces', []))} that rest on more than the core pieces "
      "(bridges, shapes, time) and have no worked example among these.")
    a("")
    a("![Heat map: pieces of the axioms down the side, worked examples across](coverage.svg)")
    a("")
    a("## The gaps")
    a("")
    if unused:
        a("**Pieces no worked example exercises:**")
        a("")
        for p in unused:
            a(f"- `{p}`: {name[p]} ({dict((q[0], q[2]) for q in PIECES)[p]})")
        a("")
    if only_decl:
        a("**Pieces only declared, never seen by the tracer** (an example says it uses them, but writes the move inline):")
        a("")
        for p in only_decl:
            a(f"- `{p}`: {name[p]}, declared by " + ", ".join(ex["id"] for ex in used[p]))
        a("")
    if thin:
        a("**Pieces with a single example:** " + "; ".join(f"`{p}` ({used[p][0]['id']})" for p in thin) + ".")
        a("")
    if unbacked:
        a("**Teachers' note rows with no runnable check behind them:** " +
          "; ".join(ex["title"] for ex in unbacked) + ".")
        a("")
    else:
        a("**Teachers' note rows with no runnable check behind them:** none; every row points to checks that run.")
        a("")
    text = {row["id"]: row["claim"] for row in claims}
    for st in ("no worked example", "partly worked", "worked, partly by declaration"):
        ids = cstat.get(st, [])
        if ids:
            a(f"**Claims, {st}:** " + ", ".join(ids) + ".")
            a("")
    beyond = cstat.get("beyond the core pieces", [])
    if beyond:
        a(f"**Claims no worked example reaches ({len(beyond)}):** they rest on more than the core pieces (a bridge to "
          "physics, a shape, the time study), and none of the worked examples here runs through them. The biggest gap.")
        a("")
        branch = {row["id"]: row["branch"] for row in claims}
        for cid in beyond:
            t = text[cid]
            t = t if len(t) <= 110 else t[:109].rsplit(" ", 1)[0] + " …"
            a(f"- {cid} (branch {branch[cid]}): {t}")
        a("")
    a("A gap is not a fault in the theory. It says where a worked example would add the most: a piece or claim that "
      "only proofs and unit tests touch, with nothing a reader can run through and watch.")
    a("")
    a("## Pieces")
    a("")
    a("| Piece | What it is | Claims | Examples using it |")
    a("|---|---|---|---|")
    for pid, nm, cl in PIECES:
        ex_ids = ", ".join(ex["id"] + ("" if cell(ex, pid) == 2 else "*") for ex in used[pid]) or "**none**"
        a(f"| `{pid}` | {nm} | {cl} | {ex_ids} |")
    a("")
    a("\\* declared with `# uses:`, not seen by the tracer.")
    a("")
    a("## Worked examples")
    a("")
    a("| Id | Example | Pieces |")
    a("|---|---|---|")
    for ex in examples:
        ps = [p for p in PIECE_IDS if cell(ex, p)]
        label = ex["title"]
        if ex["source"] in ("jets", "side"):
            label += " (checks " + ", ".join(ex["checks"]) + ")"
        if ex["source"] == "teaching":
            label = "Teachers' note: " + label + (" (backed by " + ", ".join(ex["backing"]) + ")" if ex["backing"] else " (no check)")
        a(f"| {ex['id']} | {label.replace('|', '/')} | " + ", ".join(p + ("" if cell(ex, p) == 2 else "*") for p in ps) + " |")
    a("")
    a("## Claims")
    a("")
    a("| Claim | Status | Core pieces it rests on |")
    a("|---|---|---|")
    for row in claims:
        st, ps = status[row["id"]]
        a(f"| {row['id']} | {st} | {', '.join(ps) or '(none)'} |")
    a("")
    a("## How it reads the examples")
    a("")
    a("- **The tracer** (`sys.setprofile`) sees every Python call while an example runs. A call of the operation (`circ`, "
      "`law`) is read by its values: k = 0 is the flat dial, an argument at −1/k is the wall, a result of 0 from a nonzero "
      "input is a way back, the same pair in both orders is commutativity, both groupings of three is associativity, "
      "a result fed back in with the same step is the operation's power, a new entry written from the last result and an "
      "earlier one is the write rule, and the same step at two dials with every value scaled by the dials is the units "
      "piece. Named moves (`law_inv`, `forward`, `backward`, "
      "`symmetric`, the jet's `D`, `S`, `solve`, a line's `as_line` and `stack`, `two_dial`, `lawq`) count for the "
      "piece they implement; stacking two lines whose dials (m − 1)/b differ is the two-dials gap; a jet product at "
      "step 0 is the flat dial, and dividing by a jet with a sample at 0 is the wall.")
    a("- **The gallery** (0.5): each entry is one example. **The jet solver** (7.2.9): each check is traced on its own "
      "(the pieces used since the previous check), and checks are grouped by the README step that first names them. "
      "**The textbook side by side** (7.2.10): each check is traced on its own, with its helper `sbs.py`, and "
      "grouped by the chapter sections of its checks.py. **The teachers' note:** every table whose header has "
      "\"Textbook\" is read row by row; a row gets the pieces of the checks it points to (\"Step 12\", a check id, a "
      "link to a page whose checks are then traced too, or a Stewart section such as §3.4, matched to the 7.2.10 "
      "check for that section and, when a section has several, the one whose name shares the most words with the "
      "row). New rows, such as more side-by-sides from a textbook, are picked up on the next run.")
    a("- **To add a source** or a named move, edit the lists at the top of `tools/law_coverage.py`.")
    a("")
    a("## Assumptions")
    a("")
    a("- The tracer sees calls, not lines: a move written inline (such as (1 + z₁)(1 + z₂) − 1 for the lift) is invisible "
      "unless the example declares it with `# uses:`. So a blank cell means \"not seen\", and a piece can be used more "
      "often than the map shows, never less.")
    a("- Recognising a piece from values is a heuristic: a call at an argument equal to −1/k counts as the wall, a result "
      "of exactly 0 as a way back. The self-test (`--selftest`) checks each detector on small known cases.")
    a("- Claim status says whether a worked example touches every core piece a claim rests on, not that the example "
      "proves the claim. Proofs are in the Lean library; the map is about what a reader can run and watch.")
    a("- The pieces list is a choice, kept short on purpose (an idea, not a catalog).")
    a("")
    a("## Known vs new")
    a("")
    a("Coverage measurement is standard software practice (statement and branch coverage, as in coverage.py). Using "
      "it to see which parts of a mathematical theory the worked examples exercise is a small adaptation; nothing here "
      "is new mathematics.")
    a("")
    return "\n".join(L)


# -- self-test of the tracer ------------------------------------------------------------------------
def selftest():
    def circ(a, b, k):
        return a + b + k * a * b

    def stack(f, g):
        return (f[0] * g[0], f[0] * g[1] + f[1])

    def run(fn):
        p = Probe([__file__])
        sys.setprofile(p.hook)
        try:
            fn()
        finally:
            sys.setprofile(None)
        return p.finish()

    F = Fraction
    cases = [
        ("flat dial", lambda: circ(F(1), F(2), 0), {"law", "flat"}),
        ("wall", lambda: circ(F(-1, 2), F(3), 2), {"law", "wall"}),
        ("way back", lambda: circ(F(1), F(-1, 2), 1), {"law", "wayback"}),
        ("identity", lambda: circ(F(0), F(5), 3), {"law", "identity"}),
        ("commute", lambda: (circ(F(1), F(2), 3), circ(F(2), F(1), 3)), {"law", "commute"}),
        ("assoc", lambda: (circ(circ(F(1), F(2), 3), F(4), 3), circ(F(1), circ(F(2), F(4), 3), 3)), {"law", "assoc"}),
        ("power", lambda: circ(circ(F(1), F(2), 3), F(2), 3), {"law", "power"}),
        ("two dials", lambda: stack((F(9, 5), F(32)), (F(1), F(273))), {"line", "twodials"}),
        ("one dial", lambda: stack((F(9, 5), F(32)), (F(7, 5), F(16))), {"line"}),
    ]
    as_line = lambda a, k: (1 + k * a, a)
    cases.append(("lambda named by its variable", lambda: as_line(F(32), F(1, 40)), {"line", "lift"}))
    cases.append(("units", lambda: (circ(F(10), F(20), F(1, 100)), circ(F(1, 10), F(1, 5), 1)), {"law", "units"}))

    def log():                                  # a log that writes itself: next = last o_k the entry before
        L = [F(1), F(2)]
        for _ in range(4):
            L.append(circ(L[-1], L[-2], 1))
    cases.append(("write", log, {"law", "write"}))
    ok = True
    for name, fn, want in cases:
        got = run(fn)
        good = got == want
        ok &= good
        print(("PASS " if good else "FAIL ") + f"tracer self-test: {name} -> {sorted(got)}" + ("" if good else f" (wanted {sorted(want)})"))
    return ok


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--check", action="store_true", help="fail if the generated files differ from those on disk")
    ap.add_argument("--selftest", action="store_true", help="only run the tracer's self-test")
    args = ap.parse_args()
    if args.selftest:
        sys.exit(0 if selftest() else 1)
    t0 = time.perf_counter()
    good = selftest() if args.check else True
    examples, claims, jet_rows, jet_steps, secs = collect()
    outputs = {OUT_MD: render_md(examples, claims, jet_rows, jet_steps), OUT_CSV: render_csv(examples),
               OUT_SVG: render_svg(examples)}
    wall = time.perf_counter() - t0
    if args.check:
        for path, text in outputs.items():
            if not path.exists() or path.read_text(encoding="utf-8") != text:
                print(f"FAIL {path.relative_to(ROOT)} is out of date: run python3 tools/law_coverage.py")
                good = False
        fast = wall <= SUITE_SECONDS
        print(("PASS " if fast else "FAIL ") + f"coverage run took {wall:.1f} s (limit {SUITE_SECONDS:g} s)")
        good &= fast
        sys.exit(0 if good else 1)
    for path, text in outputs.items():
        path.write_text(text, encoding="utf-8")
    used = sum(1 for p in PIECE_IDS if any(cell(ex, p) for ex in examples))
    print(f"{used}/{len(PIECES)} pieces exercised across {len(examples)} worked examples ({wall:.1f} s); "
          f"wrote {', '.join(str(p.relative_to(ROOT)) for p in outputs)}")


if __name__ == "__main__":
    main()
