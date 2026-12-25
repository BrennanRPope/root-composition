"""3.3.3.4.16: which local rules of shares each way of sharing out the runs obeys. Exact, whole numbers and fractions.
A log is a start at rest and a list of steps; a step is a turn (table, scale) or a reading (question, answer)."""
import json, os, random
from fractions import Fraction as F
at = os.path.dirname(os.path.abspath(__file__)); n_pass = total = 0; rng = random.Random(16); N = 4
def check(name, ok, info=""):
    global n_pass, total
    total += 1; n_pass += bool(ok); print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)
def mul(A, B): return tuple(tuple(sum(a * b for a, b in zip(r, c)) for c in zip(*B)) for r in A)
def eye(n): return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
def table(e): return e[1] if e[0] == "turn" else tuple(tuple(int(i == j and e[1][i] == e[2]) for j in range(len(e[1]))) for i in range(len(e[1])))
def whole(n, s):
    M, q = eye(n), 1
    for e in s: M = mul(table(e), M); q *= e[2] if e[0] == "turn" else 1
    return M, q
def record(l): n, z, s = l; M, q = whole(n, s); return tuple(r[z] for r in M), q
def squares(l): v, q = record(l); return F(sum(x * x for x in v), q)
def blind(l): n, z, s = l; M, q = whole(n, s); return F(sum(x * x for r in M for x in r), q * n)
def places(l): n, z, s = l; w = F(1); [w := w * F(sum(a == e[2] for a in e[1]), n) for e in s if e[0] == "read"]; return w
def frozen(l): return F(1)
def a_turn():
    a, b = rng.choice(((0, 1), (1, 1), (2, 1), (3, 1), (3, 2))); p = rng.sample(range(N), N); M = [[0] * N for _ in range(N)]
    for i, j in zip(p[::2], p[1::2]): M[i][i], M[i][j], M[j][i], M[j][j] = a, -b, b, a
    return ("turn", tuple(map(tuple, M)), a * a + b * b)
def a_read(): ask = tuple(rng.randrange(3) for _ in range(N)); return ("read", ask, rng.choice(ask))
def steps(k): return tuple(a_turn() if rng.random() < .5 else a_read() for _ in range(k))
def beside(e, m): return ("turn", tuple(tuple(e[1][i // m][j // m] * (i % m == j % m) for j in range(len(e[1]) * m)) for i in range(len(e[1]) * m)), e[2]) if e[0] == "turn" else ("read", tuple(e[1][i // m] for i in range(len(e[1]) * m)), e[2])
def swap(i, j): p = list(range(N)); p[i], p[j] = j, i; return ("turn", tuple(tuple(int(p[r] == c) for c in range(N)) for r in range(N)), 1)
def pairs(k):
    """Two runs of steps that do the same to every record: a reading done twice; a reading, then two places swapped, and the swap first; two turns as one."""
    e, (i, j), t, u = a_read(), rng.sample(range(N), 2), a_turn(), a_turn(); w = swap(i, j); f = list(e[1]); f[i], f[j] = f[j], f[i]
    return [((e,), (e, e)), ((e, w), (w, ("read", tuple(f), e[2]))), ((t, u), (("turn", mul(u[1], t[1]), t[2] * u[2]),))][k % 3]
def rules(f):
    bad = set()
    for k in range(400):
        z = rng.randrange(N); s, r = steps(rng.randint(0, 3)), steps(rng.randint(1, 2)); l = (N, z, s); t = a_turn(); ask = a_read()[1]
        if f((N, z, ())) != 1: bad.add("starts")
        if sum(f((N, z, s + (("read", ask, a),))) for a in range(3)) != f(l): bad.add("splits")
        if f((N, z, s + (t,))) != f(l): bad.add("turns")
        if f((2 * N, 2 * z, tuple(beside(e, 2) for e in s))) != f(l): bad.add("idle")
        x, y = pairs(k)
        if f((N, z, s + x)) != f((N, z, s + y)): bad.add("a step is what it does")
        # one record, two pasts: at rest at z, and at rest at z then looked at and found there; and an empty record from two places
        look = ("read", tuple(int(i == z) for i in range(N)), 1); miss = ("read", look[1], 0); o = rng.randrange(N)
        for a, b in (((N, z, ()), (N, z, (look,))), ((N, z, (miss,)), (N, z, (miss, swap(z, o)) if o != z else (miss,)))):
            assert record(a) == record(b)
            if f((N, z, a[2] + r)) * f(b) != f((N, z, b[2] + r)) * f(a): bad.add("the next step reads the record")
    return bad
R = {f.__name__: rules(f) for f in (squares, blind, places, frozen)}
check("W1 the squares obey every local rule", not R["squares"], "400 random logs on four places")
check("W2 without \"the next step reads the record\" something else fits: shares that are blind to where the strands started", R["blind"] == {"the next step reads the record"})
check("W3 without \"a step is what it does\" something else fits: every place alike at each reading", R["places"] == {"a step is what it does"})
check("W4 without \"a reading splits\" something else fits: every log has the share of the whole", R["frozen"] == {"splits"})
print(f"\n{n_pass}/{total} pass")
json.dump({k: sorted(v) for k, v in R.items()}, open(os.path.join(at, "results.json"), "w"), indent=1)
