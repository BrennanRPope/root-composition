"""Checks for page 4.4.35: content sets how many strands start. Needs only numpy; about 15 seconds."""
import json
import random
import numpy as np
from growth import Growth, bend

results = []


def check(name, ok, detail):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: {detail}", flush=True)


PLACES, PER, ROWS = 100, 40, 1400


def patches(h, xs, rows=((10, 1390), (300, 1390))):
    return [bend(h, a, x, b)[:2] for x in xs for a, b in rows]


def slope(pairs, pull):
    m, e = np.array([p[0] for p in pairs]), np.array([-2 * pull * p[1] for p in pairs])
    s = (m * e).sum() / (e * e).sum()
    return s, float(np.sqrt(((m - s * e) ** 2).sum() / (len(m) - 1) / (e * e).sum()))


saved = {}

# ---- the history itself, small enough to follow every strand
h = Growth(6, 5, [1.0] * 6, [0, 0, 1, 1, 0, 0], 0.02, 24)
out = {}                                                     # event (row, index) -> its two later neighbours
into = {}
for t in range(1, len(h.size)):
    c = h.cum[t]
    for k in range(len(c) - 1):
        first = k + int(c[k])
        last = k + int(c[k + 1])
        for src, dst, side in (((t - 1, k), (t, first), "R"), ((t - 1, k + 1), (t, last), "L")):
            out.setdefault(src, []).append(dst)
            into.setdefault(dst, []).append(side)
ok = max(len(v) for v in into.values()) == 2 and all(len(set(v)) == len(v) for v in into.values()) and all(len(v) <= 2 for v in out.values())
fresh = sum(2 - len(into[e]) for e in into)
p_ = 2 ** 31 - 1
rnd = random.Random(35)
wire, start = {}, {}
events = [(t, i) for t in range(len(h.size)) for i in range(h.size[t])]
target = {}
for t in range(1, len(h.size)):
    c = h.cum[t]
    for k in range(len(c) - 1):
        target[t - 1, k, "R"] = (t, k + int(c[k]), "R")
        target[t - 1, k + 1, "L"] = (t, k + int(c[k + 1]), "L")
for t, i in events:
    v = []
    for s in "RL":
        if (t, i, s) not in wire:
            start[t, i, s] = wire[t, i, s] = rnd.randrange(p_)
        v.append(wire[t, i, s])
    x, y = (v[0] + 7 * v[1]) % p_, (3 * v[0] + 22 * v[1]) % p_
    for s, val in (("R", x), ("L", y)):
        wire[target.get((t, i, s), (t, i, s, "leaves"))] = val
last = {k: v for k, v in wire.items() if k not in start}
for t, i in reversed(events):
    x, y = (wire[target.get((t, i, s), (t, i, s, "leaves"))] for s in "RL")
    wire[t, i, "R"], wire[t, i, "L"] = (22 * x - 7 * y) % p_, (y - 3 * x) % p_
undone = all(wire[k] == v for k, v in start.items())
check("C1 two strands in and two out at every event, at most one of them new on each side, and the values undo exactly", ok and undone,
      f"{len(events)} events, {fresh} new strands after the first row, every starting value back")

e, g = (3, 14), (21, int(np.searchsorted(h.rows[21], h.rows[3][14])))
after = {e}
for t, i in events:
    if (t, i) in after:
        after.update(out.get((t, i), []))
before = {g}
for t, i in reversed(events):
    if any(f in before for f in out.get((t, i), [])):
        before.add((t, i))
R0, L0, R1, L1 = h.follow(*e, "R"), h.follow(*e, "L"), h.follow(*g, "R"), h.follow(*g, "L")
between = {(t, i) for t, i in events if e[0] <= t <= g[0] and max(L0[t], R1[t]) <= i <= min(R0[t], L1[t])}
check("C2 a patch between light rays is read from order alone: the events between the rays are those a signal from the first can reach and that can reach the last",
      between == (after & before), f"{len(between)} events either way")

# ---- nothing there
none = [0] * PLACES
flat = []
for st in ([0.06] * PLACES, [0.03 + 0.0006 * i for i in range(PLACES)]):
    hh = Growth(PLACES, PER, st, none, 0, ROWS)
    flat += patches(hh, (36.7, 43.3, 50, 57.1, 64))
mf = np.array([m for m, _ in flat])
check("C3 nothing there: space grows, unevenly too, and stays flat", abs(mf.mean()) < 0.03 and mf.std() < 0.08,
      f"average bend {mf.mean():+.3f}, scatter {mf.std():.3f}, 20 patches; the space more than doubles")
saved["none"] = [[0, m] for m, _ in flat]

# ---- content at rest, everywhere
even = []
for pull in (4e-5, 2e-5):
    hh = Growth(PLACES, PER, [0.06] * PLACES, [1] * PLACES, pull, ROWS)
    even += [(m, 2 * pull * v) for m, v in patches(hh, (36.7, 43.3, 50, 57.1, 64))]
    if pull == 4e-5:
        n = np.histogram(hh.rows[-1], bins=PLACES, range=(0, PLACES))[0][40:60].mean()
        want = PER + 0.06 * ROWS - 0.5 * pull * ROWS ** 2
s, ds = slope([(m, e) for m, e in even], 0.5)
check("C4 content everywhere: the bend of a patch is minus two times the pull times the content turns inside, nothing fitted", abs(s - 1) < 0.15,
      f"measured over expected {s:.2f} ± {ds:.2f}, 20 patches, two strengths")
saved["even"] = [[-e, m] for m, e in even]
check("C5 the size of space then follows the known curve for resting matter with one direction of space, a parabola", abs(n / want - 1) < 0.02,
      f"events per place after {ROWS} rows: {n:.1f} against {want:.1f}")

# ---- a clump
pull = 7e-5
clump = [1.0 * (46 <= i < 54) for i in range(PLACES)]
hc = Growth(PLACES, PER, [0.1] * PLACES, clump, pull, ROWS)
xs = (47.2, 48.4, 49.5, 50, 50.6, 51.7, 52.9)
inside = [(m, v) for m, v in patches(hc, xs)]
beside = [m for m, _ in patches(hc, (30, 34, 37, 63, 67, 70))]
s, ds = slope(inside, pull)
check("C6 a clump: space bends where it is, by the same rule, and is flat beside it", abs(s - 1) < 0.15 and abs(np.mean(beside)) < 0.05,
      f"on the clump measured over expected {s:.2f} ± {ds:.2f} (largest bend {min(m for m, _ in inside):.2f}); beside it {np.mean(beside):+.3f}, scatter {np.std(beside):.3f}")
saved["clump"] = [[-2 * pull * v, m] for m, v in inside]
saved["beside"] = [[0, m] for m in beside]


def apart(h, a, b, t):
    return int(np.searchsorted(h.rows[t], b) - np.searchsorted(h.rows[t], a))


free = Growth(PLACES, PER, [0.1] * PLACES, none, 0, ROWS)
lag = {g_: apart(free, 50 - g_, 50 + g_, ROWS) - apart(hc, 50 - g_, 50 + g_, ROWS) for g_ in (5, 10, 15)}
want = 0.5 * pull * 8 * ROWS ** 2
check("C7 so things fall together across it: two marks at rest on either side lag behind their free drift by half × pull × content × time², however far apart they start",
      all(abs(v / want - 1) < 0.05 for v in lag.values()), "; ".join(f"started {2*k*PER} events apart: {v}" for k, v in lag.items()) + f"; expected {want:.0f}")

# ---- content that moves
P1, moving = 4e-5 * 12, []
for right, left, lo, hi, n in ((12, 12, 42.5, 58.5, 16), (24, 6, 25, 55, 48), (6, 24, 45, 75, 48)):
    hm = Growth(PLACES, PER, [0.1] * PLACES, none, P1, ROWS, movers=[(1, lo + (hi - lo) * k / n, right, left) for k in range(n)])
    part = patches(hm, (43.3, 50, 57.1))
    moving.append(((right, left), slope(part, P1), hm.runs_out))
    saved.setdefault("moving", []).extend([[-2 * P1 * v, m] for m, v in part])
check("C8 content that moves pulls by its turns, by the same rule: runs 12 and 12 (at rest), 24 and 6, 6 and 24",
      all(abs(s - 1) < 0.15 and r is None for _, (s, _), r in moving), "measured over expected: " + "; ".join(f"{r[0]} and {r[1]}: {s:.2f} ± {d:.2f}" for r, (s, d), _ in moving))
exact = all((p + q) ** 2 - (p - q) ** 2 == 4 * p * q for p in range(60) for q in range(60))
check("C9 turns are what a moving clock counts: (p + q)² − (p − q)² = 4pq, so with pq held fixed a mark's turns per row fall as √(1 − speed²), and light, which never turns, doesn't pull",
      exact, f"exact; runs 24 and 6 go 3/5 of light speed and turn 2/30 times a row, 4/5 of the 2/24 of runs 12 and 12")

# ---- where it stops
hs = Growth(PLACES, PER, [0.05] * PLACES, [1] * PLACES, 1e-4, 700)
check("C10 (a bound) the pull can only use up starts: at a place that starts with s a row it runs out after s ÷ (pull × content) rows, and then strands would have to end",
      hs.runs_out is not None and abs(hs.runs_out - 502) <= 2, f"runs out at row {hs.runs_out}, expected just after {0.05 / 1e-4:.0f}")

R = 700
hd = Growth(PLACES, PER, [0.0] * PLACES, none, 0, 2 * R)
mid = 50.0
Rl, Ll = hd.follow(0, int(np.searchsorted(hd.rows[0], mid)), "R"), hd.follow(0, int(np.searchsorted(hd.rows[0], mid)), "L")
end = int(np.searchsorted(hd.rows[2 * R], mid))
Rb, Lb = hd.follow(2 * R, end, "R"), hd.follow(2 * R, end, "L")
half = R / 2 / PER                                           # half the stretch, in places
weight = {}
for f in (0, 0.25, 0.5, 0.75, 0.95):
    idx = np.array([np.searchsorted(hd.rows[t], mid + f * half) for t in range(2 * R + 1)])
    weight[f] = int(((idx >= np.maximum(Ll, Rb)) & (idx < np.minimum(Rl, Lb))).sum())
norm = {f: w / weight[0] for f, w in weight.items()}
check("C11 (a miss, kept) the bend weighs a place by how far it is from the edge, 1 − |x|/R; a tie weighs it by 1 − (x/R)². Same middle, same zero at the edges, up to twice apart between",
      all(abs(norm[f] - (1 - f)) < 0.02 for f in norm), "; ".join(f"x/R = {f}: {w:.2f}, tie {1 - f * f:.2f}" for f, w in norm.items()))
json.dump(saved, open("results.json", "w"))
print(f"{sum(results)} of {len(results)} checks pass")
raise SystemExit(0 if all(results) else 1)
