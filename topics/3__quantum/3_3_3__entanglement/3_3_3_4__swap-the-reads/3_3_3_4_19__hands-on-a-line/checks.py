"""3.3.3.4.19: the clock's tick on rings and lines, and the two parts of each cell that it turns. Strength m^2/(k^2 + m^2). Exact with whole numbers and fractions; L4 uses decimals."""
import json, math, os, random
from fractions import Fraction as F
at = os.path.dirname(os.path.abspath(__file__)); n_pass = total = 0; rng = random.Random(19)
def check(name, ok, info=""):
    global n_pass, total
    total += 1; n_pass += bool(ok); print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)
def tick(n, x, y): L = len(x); return [2 * y[j] - x[j] + n * (y[j - 1] + y[(j + 1) % L] - 2 * y[j]) for j in range(L)]
def parts(a, b, t, x, y, side=-1): L = len(x); return [(a + b) * y[j] - b * x[j] - a * x[(j + side) % L] for j in range(L)], [t * (x[j] - x[(j + side) % L]) for j in range(L)]
def turned(k, m, A, S):
    """Turn in each cell, step the second part over by one, turn back, step back. Divided by k^2 + m^2."""
    L, N = len(A), k * k + m * m; P = [k * A[j] - m * S[j] for j in range(L)]; Q = [m * A[j] + k * S[j] for j in range(L)]
    A2 = [k * P[j] + m * Q[(j + 1) % L] for j in range(L)]; H = [k * Q[(j + 1) % L] - m * P[j] for j in range(L)]
    return [x / N for x in A2], [H[j - 1] / N for j in range(L)]
sq = lambda *v: sum(x * x for w in v for x in w)
PAIRS = [(1, 1), (2, 1), (3, 1), (1, 2), (3, 2), (1, 0), (0, 1)]
same = kept = drift = True
for L in range(2, 10):
    for k, m in PAIRS:
        a, b, t = F(m * m), F(k * k), F(k * m); n = a / (a + b); x, y = ([F(rng.randint(-9, 9), rng.randint(1, 4)) for _ in range(L)] for _ in (0, 1)); z = tick(n, x, y); w = tick(n, y, z)
        A, S = parts(a, b, t, x, y); same &= turned(k, m, A, S) == parts(a, b, t, y, z); kept &= sq(A, S) == sq(*parts(a, b, t, y, z)) == sq(*parts(a, b, t, z, w))
        E = lambda x, y: (a + b) ** 2 * (sum((q - p) ** 2 for p, q in zip(x, y)) + n * sum((y[j] - y[j - 1]) * (x[j] - x[j - 1]) for j in range(L))); D = lambda x, y: a * (a + b) * sum(y[j] * (x[(j + 1) % L] - x[j - 1]) for j in range(L))
        one, two = sq(*parts(a, b, t, x, y)), sq(*parts(a, b, t, x, y, 1)); drift &= one == E(x, y) + D(x, y) and two == E(x, y) - D(x, y) and D(x, y) == D(y, z) and E(x, y) == E(y, z)
check("L1 the tick turns the parts, and as turn, step, turn back", same, "rings of 2 to 9 cells, seven strengths from 0 to 1, exact")
check("L2 the squares of all parts stay the same, tick after tick", kept)
check("L3 squares = the kept quantity of axiom 3c plus the drift; the other neighbour gives it minus the drift; both stay", drift)
odds = reach = True; L = 41; j0 = 20
for k, m in PAIRS:
    A, S = [F(0)] * L, [F(0)] * L; A[j0] = F(1); N = k * k + m * m
    for T in range(1, 9):
        A, S = turned(k, m, A, S); here = [A[j] ** 2 + S[j] ** 2 for j in range(L)]; reach &= sum(here) == 1 and all(here[j] == 0 for j in range(L) if abs(j - j0) > T)
        if T == 1: odds &= here[j0] == F(k * k, N) and here[j0 - 1] + here[j0 + 1] == F(m * m, N)
check("L4 a strand leaves its cell with odds equal to the strength", odds, "one tick, seven strengths")
check("L5 after T ticks it is never found more than T cells away", reach, "T up to 8; the hands of 3.3.3.4.17 stretched to a line had 0.81 % two or more cells off after one")
def run(k, m, T):
    L = 2 * T + 21; c = L // 2; A, S = [0.0] * L, [0.0] * L; A[c] = 1.0
    for _ in range(T): A, S = turned(k, m, A, S)
    return [A[c + d] ** 2 + S[c + d] ** 2 for d in range(-T, T + 1)]
T = 120; res = {}; good = True
for k, m in [(3, 1), (1, 1), (1, 2)]:
    n = m * m / (k * k + m * m); r = run(k, m, T); left = max(range(T + 1), key=lambda i: r[T - i]); good &= abs(left / T - math.sqrt(n)) < .05; res[f"{m*m}/{k*k+m*m}"] = [round(x, 7) for x in r]; print(f"     strength {n:.2f}: the front sits {left} cells out after {T} ticks, {left/T:.3f} a tick; root of the strength {math.sqrt(n):.3f}")
check("L6 left alone for many ticks, its front runs at the root of the strength", good, "in cells per tick; strength 1 gives one cell a tick, light's pace")
print(f"\n{n_pass}/{total} pass")
json.dump({"ticks": T, "odds_after": res}, open(os.path.join(at, "results.json"), "w"))
