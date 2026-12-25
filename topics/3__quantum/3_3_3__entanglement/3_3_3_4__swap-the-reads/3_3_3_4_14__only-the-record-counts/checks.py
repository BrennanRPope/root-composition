"""3.3.3.4.14: shares that hang on the record alone. Exact, whole numbers and fractions."""
import json, os, random
from fractions import Fraction as F
from math import gcd
at = os.path.dirname(os.path.abspath(__file__)); n_pass = total = 0; rng = random.Random(14)
def check(name, ok, info=""):
    global n_pass, total
    total += 1; n_pass += bool(ok); print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)
def times(M, v): return [sum(a * b for a, b in zip(row, v)) for row in M]
def mirror(a, b):
    """The turn of 3.3.3.4.8 that takes the arrow a onto b, at right angles to it and as long: L on the diagonal less (a - b)(a - b)."""
    L = sum(x * x for x in a); d = [x - y for x, y in zip(a, b)]; return [[(L if i == j else 0) - d[i] * d[j] for j in range(len(a))] for i in range(len(a))], L
def is_turn(M, q): return all(sum(x * y for x, y in zip(M[i], M[j])) == (q if i == j else 0) for i in range(len(M)) for j in range(len(M)))
def two(n, i, j, a, b):
    M = [[0] * n for _ in range(n)]
    for k in range(n): M[k][k] = 1
    M[i][i], M[i][j], M[j][i], M[j][j] = a, -b, b, a
    return M
def random_turn(n):
    """Pairs of entries turned alike, so that the scale is one number."""
    a, b = rng.choice(((1, 1), (2, 1), (3, 1), (3, 2), (4, 1))); p = rng.sample(range(n), n); M = [[0] * n for _ in range(n)]
    for i, j in zip(p[::2], p[1::2]): M[i][i], M[i][j], M[j][i], M[j][j] = a, -b, b, a
    return M, a * a + b * b
rules = {"squares": lambda v, s: F(sum(x * x for x in v), s), "fourth powers": lambda v, s: F(sum(x ** 4 for x in v), s * s), "every live arrow alike": lambda v, s: F(sum(x != 0 for x in v)), "every place alike": lambda v, s: F(len(v)) if any(v) else F(0), "the whole squared": lambda v, s: F(sum(v) ** 2, s)}
broken = {k: set() for k in rules}
for _ in range(400):
    v = [rng.randint(-3, 3) for _ in range(6)]; s = rng.randint(1, 9); M, q = random_turn(6); w = times(M, v); ask = [rng.randrange(3) for _ in v]; m = rng.randint(2, 4)
    for k, f in rules.items():
        if sum(f([x if a == b else 0 for x, a in zip(v, ask)], s) for b in range(3)) != f(v, s): broken[k].add("splits")
        if f(w, q * s) != f(v, s): broken[k].add("turns")
        if f(v + [0] * 6, s) != f(v, s): broken[k].add("waits")
        if f([m * x for x in v], m * m * s) != f(v, s): broken[k].add("only the record")
check("S1 the squares obey all the rules", not broken["squares"], "400 random records")
check("S2 no rival does", all(b for k, b in broken.items() if k != "squares"), "; ".join(f"{k}: breaks {', '.join(sorted(b))}" for k, b in broken.items() if k != "squares"))
good = 0
for n in [-7, -4, -1, 1, 2, 3, 5, 8]:
    a = [n] + [0] * (n * n); b = [0] + [1] * (n * n); M, L = mirror(a, b); good += is_turn(M, L * L) and times(M, a) == [L * x for x in b]
check("S3 one turn cuts an arrow of length n into n squared unit arrows", good == 8, "n from -7 to 8")
def key(v, s):
    g = 0
    for x in v: g = gcd(g, x)
    return ("nothing",) if g == 0 else (tuple(x // g for x in v), F(s, g * g))
def forced(arrows):
    """Take the shares as unknowns, one for each record up to scale, and write the rules down for the logs the proof uses. How many free numbers are left?"""
    names, eqs = {}, []; idx = lambda v, s: names.setdefault(key(v, s), len(names))
    n = len(arrows); cells = [(i, c) for i, x in enumerate(arrows) for c in range(x * x)]; size = n + len(cells); s0 = sum(x * x for x in arrows)
    v = list(arrows) + [0] * len(cells)
    def split(v, s, parts):
        e = {}; e[idx(v, s)] = e.get(idx(v, s), 0) + 1
        for p in parts: w = [x if i in p else 0 for i, x in enumerate(v)]; e[idx(w, s)] = e.get(idx(w, s), 0) - 1
        eqs.append(e)
    def same(v, s, w, t):
        a, b = idx(v, s), idx(w, t)
        if a != b: eqs.append({a: 1, b: -1})
    split(v, s0, [{i} for i in range(size)]); split([0] * size, 1, [{0}, set(range(1, size))]); first = None
    for i, x in enumerate(arrows):
        a = [0] * size; a[i] = x; b = [0] * i + [0] * (n - i) + [int(c[0] == i) for c in cells]; M, L = mirror(a, b); w = times(M, a); same(a, s0, w, L * L * s0); split(w, L * L * s0, [{j} for j in range(size)])
        for j in range(size):
            if w[j]:
                u = [L if k == j else 0 for k in range(size)]
                if first is None: first = (j, L)
                t = [first[1] if k == first[0] else 0 for k in range(size)]; same(u, L * L * s0, [L if k == first[0] else 0 for k in range(size)], L * L * s0)
    P = 1000003; rows = [[e.get(i, 0) % P for i in range(len(names))] for e in eqs]; rank = 0
    for c in range(len(names)):
        p = next((r for r in range(rank, len(rows)) if rows[r][c]), None)
        if p is None: continue
        rows[rank], rows[p] = rows[p], rows[rank]; inv = pow(rows[rank][c], P - 2, P); rows[rank] = [x * inv % P for x in rows[rank]]
        for r in range(len(rows)):
            if r != rank and rows[r][c]: f = rows[r][c]; rows[r] = [(x - f * y) % P for x, y in zip(rows[r], rows[rank])]
        rank += 1
    return len(names), len(names) - rank
free = {a: forced(a) for a in ((1, 1), (2, 1), (3, 2, 1), (1, 2, 2, 4))}
check("S4 the rules leave one free number, the share of the whole", all(f == 1 for _, f in free.values()), "; ".join(f"arrows {a}: {n} unknown shares, {f} free" for a, (n, f) in free.items()))
print(f"\n{n_pass}/{total} pass")
json.dump({"broken": {k: sorted(b) for k, b in broken.items()}, "free": {str(k): v for k, v in free.items()}}, open(os.path.join(at, "results.json"), "w"), indent=1)
