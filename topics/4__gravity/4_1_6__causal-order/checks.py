"""4.1.6 Causal order: the statements of Lean_4_1_6__CausalOrder.lean, checked in exact fractions.

Every check runs over a fixed grid or a seeded random sample of fractions, so a run is repeatable. These are checks, not
proofs: the proofs are the Lean file's.
"""
from fractions import Fraction as F
import itertools
import random

random.seed(416)
passed = failed = 0


def check(name, ok):
    global passed, failed
    passed, failed = passed + bool(ok), failed + (not ok)
    print(("PASS" if ok else "FAIL"), name)


# An event is (tick, place). c is the top speed of a message; q = 1/c^2 as on page 4.1.5.
def plus(c, v): return v[0] + v[1] / c
def minus(c, v): return v[0] - v[1] / c
def gap(e, f): return (f[0] - e[0], f[1] - e[1])
def before(c, e, f): return f[1] - e[1] <= c * (f[0] - e[0]) and e[1] - f[1] <= c * (f[0] - e[0])
def change(c, e, w): return (e[0] * w[0] + e[1] * w[1] / (c * c), e[0] * w[1] + e[1] * w[0])
def frame(c, a, b): return ((a + b) / 2, c * (a - b) / 2)
def is_frame(c, w): return plus(c, w) > 0 and minus(c, w) > 0
def speed(w): return w[1] / w[0]
def frac(n=9, d=6): return F(random.randint(-n, n), random.randint(1, d))
def positive(n=9, d=6): return F(random.randint(1, n), random.randint(1, d))
def event(): return (frac(), frac())


speeds_of_light = [F(1), F(3), F(2, 5)]
N = 4000
sample = [(random.choice(speeds_of_light), event(), event(), event()) for _ in range(N)]

# A
check("A1 happened before = both light readings rise",
      all(before(c, e, f) == (plus(c, e) <= plus(c, f) and minus(c, e) <= minus(c, f)) for c, e, f, _ in sample))
check("A2 partial order: each event with itself, passed on, no loops",
      all(before(c, e, e) and (not (before(c, e, f) and before(c, f, g)) or before(c, e, g))
          and (not (before(c, e, f) and before(c, f, e)) or e == f) for c, e, f, g in sample))

# B
ok = True
for c, e, f, _ in sample:
    w = frame(c, positive(), positive())
    ok &= is_frame(c, w) and w[0] > 0 and speed(w) ** 2 < c * c
    ok &= before(c, change(c, e, w), change(c, f, w)) == before(c, e, f)
check("B1 every frame below c keeps happened before, both ways", ok)


def disagreeing_frame(c, e, f):
    """The Lean proof's own frame: weight M^2 + 1 on the light reading that falls, minus its fall on the other."""
    P, M = plus(c, f) - plus(c, e), minus(c, f) - minus(c, e)
    return frame(c, M * M + 1, -P) if P < 0 else frame(c, -M, P * P + 1)


ok = both = True
concurrent = 0
for c, e, f, _ in sample:
    for a, b in ((e, f), (f, e)):
        if not before(c, a, b):
            w = disagreeing_frame(c, a, b)
            ok &= is_frame(c, w) and change(c, b, w)[0] < change(c, a, w)[0]
    if not before(c, e, f) and not before(c, f, e):
        concurrent += 1
        u, v = disagreeing_frame(c, e, f), disagreeing_frame(c, f, e)
        s = change(c, f, v)[0] - change(c, e, v)[0]
        t = change(c, e, u)[0] - change(c, f, u)[0]
        w = (s * u[0] + t * v[0], s * u[1] + t * v[1])
        both &= s > 0 and t > 0 and is_frame(c, w) and change(c, e, w)[0] == change(c, f, w)[0]
check("B2 no message possible: the written-down frame sees the other order", ok)
check(f"B3 concurrent pairs ({concurrent}): some frame sees them at one moment", both and concurrent > 500)

# C: which straight maps (P, M) -> (Pα + Mβ, Pγ + Mδ) land the corner exactly on itself?
grid = [F(n, 2) for n in range(-2, 3)]
steps = [(F(a), F(b)) for a in range(-3, 4) for b in range(-3, 4)]
found = []
for m in itertools.product(grid, repeat=4):
    al, be, ga, de = m
    if all((p * al + q * be >= 0 and p * ga + q * de >= 0) == (p >= 0 and q >= 0) for p, q in steps + [(de, -ga), (-de, ga), (-be, al), (be, -al)]):
        found.append(m)
want = [m for m in itertools.product(grid, repeat=4)
        if (m[1] == m[2] == 0 and m[0] > 0 and m[3] > 0) or (m[0] == m[3] == 0 and m[1] > 0 and m[2] > 0)]
check(f"C1 of {len(grid)**4} straight maps, only side stretches and their mirrors keep the corner ({len(found)})", found == want)

ok = True
for _ in range(N):
    c, k = random.choice(speeds_of_light), random.choice([F(1), F(2), F(-1), F(1, 3)])
    w1, w2 = frame(c, positive(), positive()), frame(c, positive(), positive())
    w = change(c, w1, w2)
    v1, v2 = speed(w1), speed(w2)
    name = lambda z: (plus(c, z) / minus(c, z) - 1) / k
    ok &= speed(w) == (v1 + v2) / (1 + v1 * v2 / (c * c)) and speed(w) ** 2 < c * c
    ok &= name(w) == name(w1) + name(w2) + k * name(w1) * name(w2)
check("C2 two frames in a row: Einstein's rule for speeds, the operation for names, still below c", ok)

# D
def kink(x): return 2 * x if x >= 0 else x
def kinked(c, e): return frame(c, kink(plus(c, e)), kink(minus(c, e)))
check("D1 the kinked map keeps happened before both ways",
      all(before(c, kinked(c, e), kinked(c, f)) == before(c, e, f) for c, e, f, _ in sample))
check("D2 the kinked map is not the same everywhere",
      gap(kinked(F(1), (F(0), F(0))), kinked(F(1), (F(1), F(0)))) != gap(kinked(F(1), (F(-1), F(0))), kinked(F(1), (F(0), F(0)))))
check("D3 a plain stretch keeps happened before",
      all(before(c, change(c, e, (F(7, 3), F(0))), change(c, f, (F(7, 3), F(0)))) == before(c, e, f) for c, e, f, _ in sample))

# E: random runs of three nodes; links are a node's next step or a message that a signal at c could carry.
inside = smaller = cuts = True
missed = 0
for run in range(60):
    c = random.choice(speeds_of_light)
    ev = [[(F(t) + F(random.randint(0, 3), 4), F(place)) for t in range(5)] for place in (0, 2, 5)]
    flat = [e for node in ev for e in node]
    links = {(node[i], node[i + 1]) for node in ev for i in range(4)}
    links |= {(e, f) for e in flat for f in flat if e != f and before(c, e, f) and random.random() < .1}
    reach = {(e, e) for e in flat} | set(links)
    for g in flat:
        reach |= {(e, f) for e in flat for f in flat if (e, g) in reach and (g, f) in reach}
    inside &= all(before(c, e, f) for e, f in reach)
    missed += sum(before(c, e, f) and (e, f) not in reach for e in flat for f in flat)
    w = frame(c, positive(), positive())
    tau = change(c, random.choice(flat), w)[0]
    now = {e for e in flat if change(c, e, w)[0] <= tau}
    cuts &= all(e in now for e in flat for f in now if before(c, e, f)) and all(e in now for e, f in reach if f in now)
check("E1 a log's order sits inside the order of signals", inside)
check(f"E2 and can be smaller ({missed} pairs a signal could order that the logs did not)", missed > 0)
check("E3 every frame's now is a consistent cut, for signals and for logs", cuts)

print(f"{passed}/{passed + failed} pass")
raise SystemExit(failed > 0)
