"""3.3.3.4.17: the tick of two neighbouring cells, and the arrows it turns. Exact, fractions and whole numbers; only the long line (X5, X6) uses decimals.
Strength a/(a + b): a parts of pull to b parts of rest. An arrow is a pair (along, across); t is the size between a and b, t*t = a*b."""
import json, math, os, random
from fractions import Fraction as F
at = os.path.dirname(os.path.abspath(__file__)); n_pass = total = 0; rng = random.Random(17)
def check(name, ok, info=""):
    global n_pass, total
    total += 1; n_pass += bool(ok); print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)
class Root:
    """p + q*sqrt(r), kept exact, so that strengths such as one third need no decimals."""
    def __init__(s, p, q=0, r=2): s.p, s.q, s.r = F(p), F(q), r
    def __add__(s, o): return Root(s.p + o.p, s.q + o.q, s.r)
    def __sub__(s, o): return Root(s.p - o.p, s.q - o.q, s.r)
    def __mul__(s, o): return Root(s.p * o.p + s.r * s.q * o.q, s.p * o.q + s.q * o.p, s.r)
    def __eq__(s, o): return (s.p, s.q) == (o.p, o.q)
def tick(n, before, now): return tuple(2 * now[i] - before[i] + 2 * n * (now[1 - i] - now[i]) for i in (0, 1))
def arrows(a, b, t, before, now, w):
    return [(w((a + b) * now[i] - b * before[i] - a * before[1 - i]), t * w(before[i] - before[1 - i])) for i in (0, 1)]
def turned(a, b, t, v, w):
    A, B = w(a), w(b); out = []
    for i in (0, 1): (p, q), (r, s) = v[i], v[1 - i]; out.append((B * p - t * q + A * r + t * s, B * q + t * p + A * s - t * r))
    return out
val = lambda: tuple(F(rng.randint(-9, 9), rng.randint(1, 5)) for _ in (0, 1))
ok = kept = True
for a, b in [(1, 2), (1, 1), (1, 8), (4, 1), (2, 1), (1, 32), (2, 9), (9, 2), (1, 0), (0, 1)]:
    r = next(r for r in (1, 2) if math.isqrt(a * b * r) ** 2 == a * b * r); w = lambda x, r=r: Root(x, 0, r); t = Root(0, F(math.isqrt(a * b * r), r), r); n = F(a, a + b)
    for _ in range(40):
        x, y = val(), val(); z = tick(n, x, y); v, u = arrows(a, b, t, x, y, w), arrows(a, b, t, y, z, w)
        ok &= all(w(a + b) * p == q for c, d in zip(u, turned(a, b, t, v, w)) for p, q in zip(c, d))
        s = w(0)
        for p in v: s = s + p[0] * p[0] + p[1] * p[1]
        kept &= s == w((a + b) ** 2 * sum((y[i] - x[i]) ** 2 for i in (0, 1)) + 2 * a * (a + b) * (y[0] - y[1]) * (x[0] - x[1]))
check("X1 a tick turns the two arrows into each other", ok, "ten strengths, one third among them, 40 starts each, exact")
check("X2 the squares of the arrows are what the tick keeps", kept)
good = True; table = {}
for k, m in [(1, 1), (2, 1), (3, 1), (1, 2), (3, 2)]:
    N = k * k + m * m; v = [(1, 0), (0, 0)]; row = []
    for T in range(1, 5):
        v = turned(m * m, k * k, k * m, v, int); there = F(v[1][0] ** 2 + v[1][1] ** 2, N ** (2 * T)); here = F(v[0][0] ** 2 + v[0][1] ** 2, N ** (2 * T))
        good &= here + there == 1; row.append(str(there))
    good &= F(row[0]) == F(m * m, N); table[f"{m*m}/{N}"] = row
check("X3 found there after one tick: the strength of the pull", good, "after 1, 2, 3, 4 ticks at strength 1/2: " + ", ".join(table["1/2"]) + "; at 1/5: " + ", ".join(table["1/5"]))
def floor(n, d): c = 2 - 4 * d * n; return all(u * u + v * v - c * u * v >= 0 for u in range(-6, 7) for v in range(-6, 7))
allowed = {d: max(F(i, 60) for i in range(1, 121) if floor(F(i, 60), d)) for d in (1, 2, 3)}
check("X4 the floor lets the strength go up to 1, 1/2, 1/3 in one, two, three directions", allowed == {1: 1, 2: F(1, 2), 3: F(1, 3)}, "so with two or more, some always stays")
def reach(n, mass, L=256):
    """One tick of a long ring: how much of an arrow that stood at one cell is found d cells off (its odds), from the waves of the ring."""
    c = [1 - (n * (2 - 2 * math.cos(2 * math.pi * q / L)) + mass) / 2 for q in range(L)]; out = []
    for d in range(L // 2):
        re = sum(x * math.cos(2 * math.pi * q * d / L) for q, x in enumerate(c)) / L; im = sum(math.sqrt(max(0, 1 - x * x)) * math.cos(2 * math.pi * q * d / L) for q, x in enumerate(c)) / L
        out.append(re * re + im * im)
    return out
free, heavy = reach(1 / 3, 0), reach(1 / 3, 1)
far = lambda r, d0: 2 * sum(r[d0:])
slope = math.log(free[32] / free[8]) / math.log(4)
check("X5 on a long line one tick's arrows reach past the next cell", far(free, 2) > 1e-3, f"found two or more cells off in {100*far(free,2):.2f} % of runs at strength 1/3, falling like distance to the power {slope:.1f}")
check("X6 with a mass the reach dies off much faster", heavy[8] < 1e-6 * free[8] and far(heavy, 2) < far(free, 2), f"two or more cells off in {100*far(heavy,2):.2f} %; at eight cells {heavy[8]:.0e} against {free[8]:.0e}")
print(f"\n{n_pass}/{total} pass")
json.dump({"crossed_after_ticks": table, "largest_strength": {d: str(n) for d, n in allowed.items()}, "reach_free": free[:20], "reach_heavy": heavy[:20]}, open(os.path.join(at, "results.json"), "w"), indent=1)
