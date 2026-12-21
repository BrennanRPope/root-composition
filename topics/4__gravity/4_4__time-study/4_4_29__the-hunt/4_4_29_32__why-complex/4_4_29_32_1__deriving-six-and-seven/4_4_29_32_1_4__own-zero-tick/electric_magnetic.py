"""Round 74: why one count is electric and the other magnetic. Run as fixed in the README before computing. A wrapped
(periodic) cubic grid; (E) whole-number levels at cells, drops on links; (M) turns on links, face turns read as the
smallest turn, cube counts as whole turns. Turns are kept in exact whole units of 1/N of a full turn."""
import random
from fractions import Fraction as Fr

random.seed(2)
L = 6; N = 12          # grid of L^3 cells, wrapped round; turns in twelfths of a full turn
cells = [(x, y, z) for x in range(L) for y in range(L) for z in range(L)]
E = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]


def add(p, e, s=1):
    return tuple((p[i] + s * e[i]) % L for i in range(3))


print("== E1: whole-number levels at cells ==")
lev = {c: random.randint(-50, 50) for c in cells}
drop = {(c, a): lev[add(c, E[a])] - lev[c] for c in cells for a in range(3)}
curl_nonzero = 0
for c in cells:
    for a in range(3):
        for b in range(a + 1, 3):
            circ = drop[(c, a)] + drop[(add(c, E[a]), b)] - drop[(add(c, E[b]), a)] - drop[(c, b)]
            curl_nonzero += circ != 0
src = [sum(drop[(c, a)] - drop[(add(c, E[a], -1), a)] for a in range(3)) for c in cells]
print("  faces with nonzero circulation: %d of %d" % (curl_nonzero, 3 * len(cells)))
print("  sources at cells range from %d to %d over %d different values: whatever the levels give, no unit forced" % (min(src), max(src), len(set(src))))
print("  total of sources over the wrapped grid: %d" % sum(src))


def smallest(t):
    """a turn in twelfths, read as its smallest turn: in (-N/2, N/2]"""
    t %= N
    return t - N if t > N // 2 else t


print("\n== M1: random turns on links ==")
turn = {(c, a): random.randint(0, N - 1) for c in cells for a in range(3)}
def face(c, a, b):
    raw = turn[(c, a)] + turn[(add(c, E[a]), b)] - turn[(add(c, E[b]), a)] - turn[(c, b)]
    return smallest(raw)
counts = {}
whole = True
for c in cells:
    tot = 0
    for a in range(3):
        b, d = [x for x in range(3) if x != a]
        # the two faces of the cube normal to axis a: the far one counted outward, the near one inward
        sgn = 1 if (a, b, d) in ((0, 1, 2), (1, 2, 0), (2, 0, 1)) else -1
        lo, hi = (b, d) if sgn == 1 else (d, b)
        tot += face(add(c, E[a]), lo, hi) - face(c, lo, hi)
    whole &= tot % N == 0
    counts[c] = tot // N
nz = {k: sum(1 for v in counts.values() if v == k) for k in sorted(set(counts.values()))}
print("  every cube's six face turns add to whole turns: %s" % whole)
print("  counts in cubes: " + ", ".join("%+d: %d" % (k, v) for k, v in nz.items()))
print("  total over the wrapped grid: %d" % sum(counts.values()))

print("\n== D1: the count in a box of cubes equals the face turns leaving it ==")
ok = True
for trial in range(50):
    x0, y0, z0 = (random.randint(0, L - 1) for _ in range(3)); w = random.randint(1, L - 2)
    box = [((x0 + i) % L, (y0 + j) % L, (z0 + k) % L) for i in range(w) for j in range(w) for k in range(w)]
    inside = sum(counts[c] for c in box)
    boxset = set(box); out = 0
    for c in box:
        for a in range(3):
            b, d = [x for x in range(3) if x != a]
            sgn = 1 if (a, b, d) in ((0, 1, 2), (1, 2, 0), (2, 0, 1)) else -1
            lo, hi = (b, d) if sgn == 1 else (d, b)
            if add(c, E[a]) not in boxset: out += face(add(c, E[a]), lo, hi)
            if add(c, E[a], -1) not in boxset: out -= face(c, lo, hi)
    ok &= out == N * inside
print("  50 random boxes: count inside equals boundary face turns in whole turns: %s" % ok)
print("\n== Q1: which is whole by itself ==")
print("  magnetic counts: whole by construction (turns are defined up to whole turns)")
print("  electric sources: any amount; whole only if something else counts them, as round 65's filled slots do")
