"""3.3.3.4.20: two mirrors in any number of directions. A state is a dictionary (set of directions as bits, cell) -> number on a torus.
Weights s_i, leftover weight c; the strength along i is s_i^2 / N with N = c^2 + sum s_i^2. M1 to M6 are exact, whole numbers and fractions; M7 uses decimals."""
import json, math, os, random
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
at = os.path.dirname(os.path.abspath(__file__)); n_pass = total = 0; rng = random.Random(20)
def check(name, ok, info=""):
    global n_pass, total
    total += 1; n_pass += bool(ok); print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)
def move(j, i, by, L): return j[:i] + ((j[i] + by) % L,) + j[i + 1:]
def mirror(c, s, psi, L, steps):
    """Direction i passes a part into the set {.., i} one step on, and out of it one step back; a minus for every higher direction in the set."""
    out = defaultdict(int); d = len(s)
    for (p, j), v in psi.items():
        out[p, j] += v * c * (-1) ** bin(p).count("1")
        for i in range(d):
            sign = (-1) ** bin(p >> (i + 1)).count("1"); inside = p >> i & 1
            # value passed from (p, j) lands at j + 1 when it leaves the set, j - 1 when it enters: next and back of the page
            out[p ^ (1 << i), move(j, i, (1 if inside else -1), L) if steps else j] += v * s[i] * sign
    return {k: v for k, v in out.items() if v}
def tick(c, s, psi, L): return mirror(c, s, mirror(c, s, psi, L, False), L, True)
def near(a, b, C): return all(a.get(k, 0) == b.get(k, 0) for k in set(a) | set(b)) if C is None else False
CASES = [(1, (1,)), (2, (1,)), (0, (1,)), (1, (1, 1)), (2, (1, 1)), (0, (3, 4)), (1, (1, 1, 1)), (3, (1, 2, 1)), (0, (1, 1, 1)), (0, (1, 2, 2)), (1, (1, 1, 1, 1))]
same = twice = kept = True
for c, s in CASES:
    d = len(s); L = 4 if d < 4 else 3; N = c * c + sum(x * x for x in s); cells = list(product(range(L), repeat=d))
    psi = {(p, j): rng.randint(-5, 5) for p in range(2 ** d) for j in cells}
    for steps in (False, True): twice &= near(mirror(c, s, mirror(c, s, psi, L, steps), L, steps), {k: N * v for k, v in psi.items()}, None)
    a = tick(c, s, psi, L); b = tick(c, s, a, L); want = {}
    for p in range(2 ** d):
        for j in cells: want[p, j] = 2 * N * a.get((p, j), 0) - N * N * psi[p, j] + sum(s[i] ** 2 * (a.get((p, move(j, i, 1, L)), 0) + a.get((p, move(j, i, -1, L)), 0) - 2 * a.get((p, j), 0)) for i in range(d))
    same &= near(b, want, None); kept &= sum(v * v for v in a.values()) == N * N * sum(v * v for v in psi.values())
check("M1 a mirror done twice gives everything back, N times over", twice, "one to four directions, eleven sets of weights, exact")
check("M2 two mirrors make every part tick by the pull along every direction", same)
check("M3 squares are kept", kept)
odds = reach = True; L = 7
for c, s in CASES[:-1]:
    d = len(s); N = c * c + sum(x * x for x in s); o = (3,) * d
    for p in range(2 ** d):
        r = tick(c, s, {(p, o): 1}, L); at_cell = defaultdict(F)
        for (q, j), v in r.items(): at_cell[j] += F(v * v, N * N)
        reach &= all(sum(abs(x - 3) for x in j) <= 1 for j in at_cell); odds &= at_cell[o] == F(c * c, N) and all(at_cell[move(o, i, 1, L)] + at_cell[move(o, i, -1, L)] == F(s[i] ** 2, N) for i in range(d))
check("M4 one tick reaches one cell along one direction", reach)
check("M5 the thing on a path stays with odds c^2/N and leaves along each direction with that direction's strength", odds, "from every set of directions")
def line_19(k, m, A, S):
    """One tick as on 3.3.3.4.19: turn in every cell, step the second part, turn back."""
    n = len(A); P = [k * a - m * b for a, b in zip(A, S)]; Q = [m * a + k * b for a, b in zip(A, S)]; H = Q[1:] + Q[:1]
    return [k * p + m * h for p, h in zip(P, H)], [k * H[j - 1] - m * P[j - 1] for j in range(n)]
same_line = True
for c, s in ((1, 1), (2, 1), (1, 3), (0, 1)):
    A, S = [rng.randint(-5, 5) for _ in range(7)], [rng.randint(-5, 5) for _ in range(7)]
    r = tick(c, (s,), {**{(0, (j,)): A[j] for j in range(7)}, **{(1, (j,)): S[j] for j in range(7)}}, 7); B, Z = line_19(c, -s, A[::-1], S[::-1])
    same_line &= all(r.get((0, (j,)), 0) == B[6 - j] and r.get((1, (j,)), 0) == Z[6 - j] for j in range(7))
check("M6 along one direction two mirrors are the turn, step and turn back of 3.3.3.4.19, seen from the other side", same_line)
import numpy as np
def spread(c, s, T, L, wide):
    """Two directions on arrays, from a hump this many cells wide (0: one cell), all four sets alike in turn: where the thing that follows a path is found after T ticks."""
    N = math.sqrt(c * c + sum(x * x for x in s)); w = np.array([c, *s]) / N; out = np.zeros((L, L)); far = np.hypot(*(np.indices((L, L)) - L // 2))
    for start in range(4):
        A = [np.zeros((L, L)) for _ in range(4)]; A[start][:] = np.exp(-far ** 2 / (4 * wide ** 2)) if wide else far == 0; A[start] /= np.linalg.norm(A[start])
        for _ in range(T):
            for steps in (0, 1):
                B = [w[0] * (-1) ** bin(p).count("1") * A[p] for p in range(4)]
                for p in range(4):
                    for i in range(2): B[p ^ (1 << i)] += w[1 + i] * (-1) ** bin(p >> (i + 1)).count("1") * (np.roll(A[p], (1 if p >> i & 1 else -1), axis=i) if steps else A[p])
                A = B
        out += sum(a * a for a in A) / 4
    return out
T, L = 60, 141; root = math.sqrt(1 / 3); x, y = np.indices((L, L)) - L // 2; r, turn = np.hypot(x, y), np.arctan2(np.minimum(abs(x), abs(y)), np.maximum(abs(x), abs(y)))
half, hump, cell = spread(1, (1, 1), T // 2, L, 3), spread(1, (1, 1), T, L, 3), spread(1, (1, 1), T, L, 0)
def front(pic, lo, hi):
    m = (turn >= lo) & (turn < hi); ring = [pic[m & (abs(r - k) < 1.5)].mean() for k in range(5, T)]; return 5 + int(np.argmax(ring))
pace = lambda lo, hi: (front(hump, lo, hi) - front(half, lo, hi)) / (T - T // 2)
along, across, out = pace(0, .15), pace(math.pi / 4 - .15, 1), float(cell[r > root * T + 5].sum())
check("M7 in a plane the front goes out round, at the root of the strength", abs(along - root) < .04 and abs(across - root) < .04 and out < .01, f"strength 1/3 each. From a smooth hump, ticks {T // 2} to {T}: {along:.3f} cells a tick along a direction, {across:.3f} halfway between two; root of the strength {root:.3f}. From a single cell: {out:.4f} of the runs lie more than 5 cells past that front")
print(f"\n{n_pass}/{total} pass")
json.dump({"ticks": T, "root": root, "hump": [[round(float(v), 7) for v in row] for row in hump[15:-15, 15:-15]]}, open(os.path.join(at, "results.json"), "w"))
