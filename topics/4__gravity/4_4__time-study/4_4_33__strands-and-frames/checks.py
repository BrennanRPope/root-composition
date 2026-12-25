"""Checks for page 4.4.33: strands and rest frames. Whole numbers throughout, apart from speeds and sizes. A few seconds."""
from collections import Counter
from math import cosh, exp, log, tanh
import random
import strands as st

results = []


def check(name, ok, detail):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: {detail}", flush=True)


R = range(-45, 46)
patch = [(a, b) for a in R for b in R]
F = lambda k: st.split((1, 0), st.unit(-k), st.unit(k))[2]          # events per copy of circuit k
ROOM = 5 ** 0.5 / 2                                                 # spacetime area per event
ticks = lambda k: sum(st.light(st.add(st.unit(k), st.unit(-k)))) / 2  # time carried by the two strands of one event

# ---- N: the nested history
share = {k: 1 / F(k) for k in (3, 9)}
lv = Counter(st.level(p) for p in patch)
check("N1 every event rides exactly one circuit; the faster the circuit, the fewer ride it",
      sum(lv.values()) == len(patch) and abs(lv[3] / len(patch) * F(3) - 1) < 0.1,
      f"steps φ^±2, φ^±6, φ^±18: one event in {F(3)} rides the second, one in {F(9)} the third; in a patch of {len(patch)}: {dict(lv)}")
two = all(st.next_event(st.next_event(p, st.level(p), s), st.level(p), s, -1) == p for p in patch for s in (-1, 1))
outs = Counter(st.next_event(p, st.level(p), s) for p in patch for s in (-1, 1))
here = set(patch)
inner = [p for p in patch if all(st.next_event(p, st.level(p), s, -1) in here for s in (-1, 1))]
check("N2 two strands in and two out at every event, each strand with one event at each end",
      two and all(outs[p] == 2 for p in inner), f"{len(patch)} events followed forward and back; {len(inner)} with both earlier events in the patch, each entered twice")
speed = {k: tanh(2 * k * log(st.PHI)) for k in (1, 3, 9, 27)}
check("N3 its signals run as near light speed as you like, level by level", speed[27] > 1 - 1e-15 and speed[1] < 0.75,
      "speeds " + ", ".join(f"1 − {1 - v:.2g}" for v in speed.values()))
J = ticks(1) + sum(share[k] * ticks(k) for k in (3, 9))
tail = [ticks(k) / F(k) for k in (3, 9, 27)]
check("N4 and only a few strands cross each unit of space at any moment, all levels together", J < 3.13 and tail[2] < 1e-9,
      f"time carried by an event's two strands: 3 on the plain circuit, plus {tail[0]:.4f}, {tail[1]:.6f}, {tail[2]:.1e} from the next levels, {J:.4f} in all; that is {J / ROOM:.3f} strands across a unit of space in the frame where left and right balance")

# values run along the strands and are mixed at each event, on whole numbers mod a prime
p_ = 2 ** 31 - 1
rnd = random.Random(33)
order = sorted(here, key=lambda q: (sum(st.light(q)), q))
wire, start = {}, {}
def gate(x, y): return (x + 7 * y) % p_, (3 * x + 22 * y) % p_           # determinant 1, so it undoes exactly
def ungate(x, y): return (22 * x - 7 * y) % p_, (y - 3 * x) % p_
for q in order:
    k = st.level(q)
    got = []
    for s in (-1, 1):
        if (q, s) not in wire:
            start[q, s] = wire[q, s] = rnd.randrange(p_)
        got.append(wire[q, s])
    for s, val in zip((-1, 1), gate(*got)):
        wire[st.next_event(q, k, s), s] = val
end = dict(wire)
for q in reversed(order):
    k = st.level(q)
    x, y = ungate(*(end[st.next_event(q, k, s), s] for s in (-1, 1)))
    end[q, -1], end[q, 1] = x, y
check("N5 values carried on its strands and mixed at each event undo exactly", all(end[key] == v for key, v in start.items()),
      f"{len(order)} events written and unwritten, {len(start)} starting values back, none wrong")

# ---- A: the arrow
def middle(eta):
    """The middle size, along one light direction, of a strand of the nested history seen at rapidity eta."""
    w = sorted((abs(st.light(st.unit(s * k))[0]) * exp(eta), sh / 2) for k, sh in ((1, 1 - share[3] - share[9]), (3, share[3]), (9, share[9])) for s in (-1, 1))
    c = 0
    for size, sh in w:
        c += sh
        if c >= 0.5:
            return size
m = [middle(e) for e in range(4)]
check("A1 a faster observer sees every strand stretched along one light direction by the same factor, so the middle size moves with it; it could be the same for all only if it were 0 or endless",
      all(abs(m[i + 1] / m[i] - exp(1)) < 1e-9 for i in range(3)), "middle size at rapidity 0, 1, 2, 3: " + ", ".join(f"{x:.2f}" for x in m))
near = []
for eta in (0, 1, 2, 4, 6):
    c = 0.0
    for k, sh in ((1, 1 - share[3] - share[9]), (3, share[3]), (9, share[9])):
        for s in (-1, 1):
            u, v = st.light(st.unit(s * k))
            c += sh / 2 * (max(u * exp(eta), v * exp(-eta)) < 4)
    near.append(c)
check("A2 so the history has a rest frame: the share of strands that look short falls away for fast observers", near[0] > 0.99 and near[-1] == 0,
      "share shorter than 4 along both light directions at rapidity 0, 1, 2, 4, 6: " + ", ".join(f"{x:.2f}" for x in near))
check("A3 the strands' arrow (their steps added up per event) is a clock direction: the count per unit of space is least in one frame and grows like cosh for everyone else",
      abs(sum(st.light(st.add(st.unit(3), st.unit(-3)))) / 2 - 18) < 1e-9 and st.add(st.unit(3), st.unit(-3))[1] == 0,
      f"arrow = ({J:.4f} of time, 0 of space); strands per unit of space at rapidity 0, 1, 2: " + ", ".join(f"{J / ROOM * cosh(e):.2f}" for e in range(3)))

# ---- G: a history that starts
fut = [q for q in ((a, b) for a in range(0, 90) for b in range(-60, 90)) if q[0] ** 2 + q[0] * q[1] - q[1] ** 2 > 0 and 2 * q[0] + q[1] > 0]
sec = {q: st.sector(q) for q in fut}
check("G1 every event after a beginning lies in exactly one wedge between two neighbouring units, at whole-number places",
      all(sec.values()) and all(st.add((s[1] * st.unit(s[0])[0], s[1] * st.unit(s[0])[1]), (s[2] * st.unit(s[0] + 1)[0], s[2] * st.unit(s[0] + 1)[1])) == q for q, s in sec.items()),
      f"{len(fut)} events")
boost = all(st.sector(st.mul(q, (1, 1))) == (s[0] + 1, s[1], s[2]) for q, s in sec.items())
check("G2 the golden boost about the beginning carries wedge to wedge and strand to strand, so the grown history looks the same to that endless family of observers",
      boost, "φ² sends wedge n to wedge n + 1 with the same places in it")
off = []
for q, (n, i, j) in sec.items():
    u, v = st.light(q)
    a, b = st.light(st.add(st.unit(n), st.unit(n + 1)))
    off.append(abs(0.5 * log(a / b) - 0.5 * log(u / v)))
check("G3 each place has its own rest frame, the one moving straight away from the beginning, to within half a wedge", max(off) <= log(st.PHI) + 1e-9,
      f"largest difference in rapidity {max(off):.3f}, half a wedge is {log(st.PHI):.3f}")
def strands_out(q):
    n, i, j = sec[q]
    return [st.unit(n), st.unit(n + 1)] + ([st.unit(n - 1)] if j == 0 else [])
into = Counter(st.add(q, w) for q in fut for w in strands_out(q))
small = [q for q in fut if q[0] < 60 and -40 < q[1] < 60 and sec[q][1] + sec[q][2] > 1]
edge, inner_ = [q for q in small if sec[q][2] == 0], [q for q in small if sec[q][2] > 0]
rows = Counter(sec[q][1] + sec[q][2] for q in fut if sec[q][0] == 0)
check("G4 it grows: inside a wedge two strands come in and two go out, on an edge one comes in and three go out, so new strands start on the edges and each row is one event longer than the last",
      all(into[q] == 2 for q in inner_) and all(into[q] == 1 for q in edge) and [rows[k] for k in (1, 5, 20)] == [1, 5, 20],
      f"{len(inner_)} inner events, {len(edge)} edge events; events in row 1, 5, 20 of one wedge: {rows[1]}, {rows[5]}, {rows[20]}")
check("G5 (a miss, kept) nothing written inside one wedge ever reaches another, since both its strands run along the edges; light crosses all of them",
      all(st.sector(st.add(q, st.unit(n + d)))[0] == n for q, (n, i, j) in sec.items() if i > 0 and j > 0 for d in (0, 1)), "every inner event's two next events stay in its wedge")

# ---- E: endlessly many strands
seen = []
for size in (10, 100, 1000, 10000):
    kinds = [k for k in range(-40, 41) if max(st.light(st.unit(k))) < size]
    seen.append((size, len(kinds), sum(sum(st.light(st.unit(k))) / 2 for k in kinds) / ROOM))
check("E1 give every event a strand for every unit and no observer is favoured, but the strands across one unit of space then grow in step with the size of the region",
      seen[3][1] - seen[2][1] <= 6 and 5 < seen[3][2] / seen[2][2] < 20,
      "; ".join(f"region {s}: {k} strands per event, {c:.0f} across a unit of space" for s, k, c in seen))
# ---- the age of an event
old = [q for q in fut if q[0] ** 2 + q[0] * q[1] - q[1] ** 2 <= 400 and abs(log(st.light(q)[0] / st.light(q)[1])) < 2]
age = {q: st.age_count(q) for q in old}
size = {q: q[0] ** 2 + q[0] * q[1] - q[1] ** 2 for q in old}
gap = [age[q] - size[q] / 5 ** 0.5 for q in old]
later = sum(1 for p in old for q in old if st.light(p)[0] < st.light(q)[0] and st.light(p)[1] < st.light(q)[1])
wrong = sum(1 for p in old for q in old if st.light(p)[0] < st.light(q)[0] and st.light(p)[1] < st.light(q)[1] and age[p] >= age[q])
check("T1 the age of an event, counted as how many events lie in its past, grows along every signal and is the same for the golden family of observers",
      wrong == 0 and all(st.age_count(st.mul(q, (1, 1))) == age[q] for q in old), f"{len(old)} events, {later} ordered pairs, none the wrong way round")
check("T2 on the golden grid it is the clock time straight from the beginning, squared, over √5, to within two events", max(map(abs, gap)) < 2, f"off by {min(gap):.2f} to {max(gap):+.2f}")
shared = Counter(age.values())
check("T3 (a bound) many events share an age, so age alone doesn't put every pair in order", sum(c for c in shared.values() if c > 1) > len(old) // 2,
      f"{sum(c for c in shared.values() if c > 1)} of {len(old)} share theirs; an event and its golden boost always do")
print(f"{sum(results)} of {len(results)} checks pass")
raise SystemExit(0 if all(results) else 1)
