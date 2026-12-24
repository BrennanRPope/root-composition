"""Page 9.2.5.9.1.8: functions on the log of steps, compaction first.
Run through tools/run_checks.py. Exact arithmetic throughout: whole numbers, fractions, or whole numbers mod a prime.
An entry is (step, mark), mark +1 taken and -1 undone, as on page 9.2.5.9.1.6. A log is a list of entries, oldest first."""
import itertools, random
from fractions import Fraction as Q

passed = 0


def check(name, ok, note=""):
    global passed
    print(("PASS " if ok else "FAIL ") + name + (f"  ({note})" if note else "")); passed += bool(ok)
    if not ok: raise SystemExit(1)


def words(d, L): return [w for n in range(1, L + 1) for w in itertools.product(range(d), repeat=n)]


def layer_aggregates(log, k, d, L, p=None):
    """Every total up to L letters on dial k, straight from a + b + k·(a·b) with directions kept apart (no short cut)."""
    r = (lambda x: x % p) if p else (lambda x: x)
    W = words(d, L)

    def compose(a, b): return {w: r(a[w] + b[w] + k * sum(a[w[:i]] * b[w[i:]] for i in range(1, len(w)))) for w in W}
    def step(v): return {w: v[w[0]] if len(w) == 1 else 0 for w in W}
    def undo(a):
        u = {}
        for w in W: u[w] = r(-a[w] - k * sum(a[w[:i]] * u[w[i:]] for i in range(1, len(w))))
        return u
    out = {w: 0 for w in W}
    for v, m in log: out = compose(out, step(v) if m == 1 else undo(step(v)))
    return out, compose, undo


def compact(log):
    """Leave out steps of nothing; let each entry cancel the kept entry beside it when one undoes the other. Newest first, as in Lean."""
    kept = []
    for v, m in reversed([e for e in log if any(e[0])]):
        if kept and kept[-1] == (v, -m): kept.pop()
        else: kept.append((v, m))
    return kept[::-1]


def net(log): return sum(m for v, m in log if any(v))


def inside(small, big):
    it = iter(big); return all(e in it for e in small)


def on_one_line(a, b, c):
    n = range(len(a)); return all(((a[i] - b[i]) * (c[j] - b[j]) - (a[j] - b[j]) * (c[i] - b[i])) == 0 for i in n for j in n)


random.seed(3)
small = lambda: (random.randint(-1, 2), random.randint(-1, 1))
def some_log(n): return [(small(), random.choice([1, 1, -1])) for _ in range(n)]


def log_with_undos(n):
    out = []
    while len(out) < n:
        if out and random.random() < 0.45: v, m = out[-1]; out.append((v, -m))
        else: out.append((small(), random.choice([1, 1, -1])))
    return out


# 1. Compaction keeps every total, on every dial
dials = [0, 1, -1, 2, Q(1, 2)]; shorter = 0
for _ in range(60):
    log = log_with_undos(random.randrange(1, 8)); c = compact(log); shorter += len(c) < len(log)
    for k in dials: assert layer_aggregates(log, k, 2, 4)[0] == layer_aggregates(c, k, 2, 4)[0]
check("compacting a log changes no layer aggregate, on dials 0, 1, -1, 2 and one half", True, f"60 logs, {shorter} of them made shorter, words of up to 4 letters")

# 2. What it keeps: only entries that were there, in their order; twice is once; the old part can be done first
for _ in range(3000):
    a, b = log_with_undos(random.randrange(0, 9)), log_with_undos(random.randrange(0, 5)); c = compact(a)
    assert inside(c, a) and compact(c) == c and compact(c + b) == compact(a + b) and compact(a + compact(b)) == compact(a + b)
check("entries are only taken out, never moved or changed; compacting twice is compacting once; compact the old part, keep appending, and nothing differs", True, "3000 pairs of logs")

# 3. The net count is settled by the totals, so a log of steps taken can't go below its steps that go somewhere
def every_log(steps, L): return [list(t) for n in range(L + 1) for t in itertools.product([(v, m) for v in steps for m in (1, -1)], repeat=n)]


def grouped(logs, d, L, p=None):
    g = {}
    for log in logs: g.setdefault(tuple(layer_aggregates(log, 1, d, L, p)[0].values()), []).append(log)
    return g


g = grouped(every_log([(1, 0), (2, 0), (3, 0)], 4), 2, 5)
assert all(len({net(l) for l in same}) == 1 for same in g.values())
check("logs with the same layer aggregates have the same net count of steps", True, f"every log of up to 4 entries from 3 steps on one line, {len(g)} sets of totals")
assert all(len(compact(l)) == min(map(len, same)) for same in g.values() for l in same if all(m == 1 for _, m in l))
check("a log of steps taken is already as short as any log with its totals", True, "same logs")

# 4. No three tips on a line: equal totals exactly when the compacted logs are equal, so compaction gives the shortest
P = [(1, 0), (0, 1), (1, 2)]; pts = [(0, 0)] + P
assert not any(on_one_line(*t) for t in itertools.combinations(pts, 3))
g = grouped(every_log(P, 4), 2, 5)
assert all(len({tuple(compact(l)) for l in same}) == 1 for same in g.values()) and len(g) == len({tuple(compact(l)) for same in g.values() for l in same})
check("with no three tips on a line, start counted, two logs have the same totals exactly when they compact to the same log", True, f"every log of up to 4 entries from 3 steps, {len(g)} sets of totals")

# 5. Three tips on a line: a trade can open a cancellation that compaction does not see
a, b, c = (1, 0), (2, 0), (3, 0); log = [(a, 1), (b, -1), (c, 1), (a, -1)]; two = [(c, 1), (b, -1)]
assert on_one_line(a, b, c) and compact(log) == log and layer_aggregates(log, 1, 2, 6)[0] == layer_aggregates(two, 1, 2, 6)[0]
check("with three tips on a line a compacted log need not be the shortest: a, undo b, c, undo a has the totals of c, undo b", True)

# 6. One partition: its own totals are the entries of the whole log that name only its directions
for _ in range(60):
    log = [((v[0], 0, 0), m) if random.random() < .5 else ((0, v[0], v[1]), m) for v, m in some_log(6)]
    for k in dials:
        whole = layer_aggregates(log, k, 3, 3)[0]
        for part in ((0,), (1, 2)):
            own = layer_aggregates([e for e in log if any(e[0][i] for i in part)], k, 3, 3)[0]
            assert all(own[w] == whole[w] for w in words(3, 3) if set(w) <= set(part))
check("one partition's layer aggregates are the whole log's, read at words in its own directions", True, "60 logs of 6 entries in two partitions, five dials")
x, y = ((1, 0), 1), ((0, 1), 1)
one, other = layer_aggregates([x, y], 1, 2, 2)[0], layer_aggregates([y, x], 1, 2, 2)[0]
assert [w for w in one if one[w] != other[w]] == [(0, 1), (1, 0)]
check("what tells two mergings of the partitions apart is only at words that mix their directions", True)

# 7. Resume from a snapshot, and a window from two of them
for _ in range(60):
    p, q = some_log(random.randrange(0, 5)), some_log(random.randrange(0, 5))
    for k in dials:
        A, compose, undo = layer_aggregates(p, k, 2, 4); B = layer_aggregates(q, k, 2, 4)[0]; AB = layer_aggregates(p + q, k, 2, 4)[0]
        assert compose(A, B) == AB and compose(undo(A), AB) == B
check("a snapshot's totals composed with those of the later entries give the whole log's; the undo of the earlier snapshot leaves the window", True, "60 pairs of logs, five dials")

print(f"{passed} checks passed")
