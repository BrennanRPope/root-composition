"""4.4.29.32.1.4 Own-zero tick: checks for the page's claims (see README.md).

1. Integers mod 3, brute force over all 3^9 ticks T(now, before): exactly 27 move with the frame's zero, and exactly 3
   of those also move with the frame's rest: next = 2·now − before + w, w = 0, 1, 2.
2. Units mod 7 (a finite group, no smoothness): the step rules h with h(c·s) = c·h(s) are exactly the 6
   multiplications, so next = now·step·w there too.
3. The dial-0 tick is the dual turn: (step + w, next) = (step + w, now)·(1 + ε), on random integers.
4. Misses: a spring with a centre breaks the own zero; a pull toward neighbours keeps it; so do a cubic pull and the
   odd, size-free pull d1³/(d1² + d2²), and neither is linear.
5. With a pull toward neighbours on a ring of 12, each wave's tick is a turn of size 1 (determinant 1): a pull toward
   the neighbours (w > 0, small) gives a circular turn, a push (w < 0) a hyperbolic one, no pull the dual one.
6. Round 2. Keeping information and the light-speed wall don't force a linear pull: a cubic pull's tick is undone
   exactly and still moves nothing more than one cell per tick. A pull that is a meeting, built from the neighbour
   displacements by the operation on dial k, is a product of powers on the lift (linear in its log), with whole
   strengths only; strength 1 moves a bump exactly one cell per tick, strength 2 blows up.
"""
import itertools
import random
import numpy as np

ok = True


def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name)
    ok = ok and cond


# 1. brute force mod 3
n = 3
cells = [(x, y) for x in range(n) for y in range(n)]
zero_ok, both_ok = [], []
for vals in itertools.product(range(n), repeat=len(cells)):
    T = dict(zip(cells, vals))
    if all(T[((c + x) % n, (c + y) % n)] == (c + T[(x, y)]) % n for c in range(n) for (x, y) in cells):
        zero_ok.append(T)
        # rest: step s = now - before; moving the rest by c moves the step by c
        if all((T[(x, (x - c - s) % n)] - x) % n == (c + T[(x, (x - s) % n)] - x) % n
               for c in range(n) for s in range(n) for x in range(n)):
            both_ok.append(T)
check("mod 3: 27 of 19683 ticks move with the frame's zero", len(zero_ok) == 27)
forms = sorted({tuple((T[(x, y)] - (2 * x - y)) % n for (x, y) in cells) for T in both_ok})
check("mod 3: exactly 3 also move with its rest, each next = 2 now - before + w",
      len(both_ok) == 3 and all(len(set(f)) == 1 for f in forms))

# 2. units mod 7: h(c s) = c h(s) only for multiplications
G = [1, 2, 3, 4, 5, 6]
passing = []
for vals in itertools.product(G, repeat=6):
    h = dict(zip(G, vals))
    if all(h[(c * s) % 7] == (c * h[s]) % 7 for c in G for s in G):
        passing.append(h)
check("units mod 7: the 6 step rules that move with the rest are the 6 multiplications",
      len(passing) == 6 and all(all(h[s] == (s * h[1]) % 7 for s in G) for h in passing))


# 3. dual tick
def dmul(a, b):
    return (a[0] * b[0], a[0] * b[1] + a[1] * b[0])


random.seed(1)
good = True
for _ in range(500):
    w, s, x = (random.randint(-50, 50) for _ in range(3))
    nxt = x + s + w
    good &= (s + w, nxt) == dmul((s + w, x), (1, 1))
check("dial 0: (step + w, next) = (step + w, now)·(1 + eps) on 500 random triples", good)

# 4. misses
spring = lambda w, x, y: 2 * x - y - w * x
check("a spring with a centre breaks the own zero", spring(1, 1 + 0, 1 + 0) != 1 + spring(1, 0, 0))


def ring(w, x, y):
    N = len(x)
    return [2 * x[i] - y[i] + w * (x[(i + 1) % N] - 2 * x[i] + x[i - 1]) for i in range(N)]


good = True
for _ in range(200):
    x = [random.randint(-9, 9) for _ in range(5)]; y = [random.randint(-9, 9) for _ in range(5)]
    c = random.randint(-9, 9); w = random.randint(-3, 3)
    good &= ring(w, [c + v for v in x], [c + v for v in y]) == [c + v for v in ring(w, x, y)]
check("a pull toward neighbours keeps the own zero (200 random rings of 5)", good)


def oddpull(d1, d2):
    return 0.0 if d1 == d2 == 0 else d1 ** 3 / (d1 ** 2 + d2 ** 2)


def tick_odd(x, y):  # three cells in a row, middle one pulled by its two differences
    d1, d2 = x[0] - x[1], x[2] - x[1]
    return 2 * x[1] - y[1] + oddpull(d1, d2)


x, y, c, lam = np.array([0.3, 1.1, -0.4]), np.array([0.2, 0.9, -0.1]), 0.7, -2.5
check("the size-free pull keeps the own zero", abs(tick_odd(x + c, y + c) - (c + tick_odd(x, y))) < 1e-12)
check("and the own size (scale by -2.5)", abs(tick_odd(lam * x, lam * y) - lam * tick_odd(x, y)) < 1e-12)
check("but isn't linear: pull(1,0) + pull(0,1) != pull(1,1)", abs(oddpull(1, 0) + oddpull(0, 1) - oddpull(1, 1)) > 0.1)

# 5. waves on a ring of 12
N = 12
kinds = {}
for w in (0.2, 0.0, -0.2):
    seen = set()
    for q in range(1, N):
        lam_q = w * (2 - 2 * np.cos(2 * np.pi * q / N))
        M = np.array([[2 - lam_q, -1.0], [1.0, 0.0]])
        tr = np.trace(M)
        assert abs(np.linalg.det(M) - 1) < 1e-12
        seen.add("circular" if abs(tr) < 2 - 1e-12 else "hyperbolic" if abs(tr) > 2 + 1e-12 else "dual")
    kinds[w] = seen
check("ring of 12, pull w = 0.2: every wave's tick is a circular turn of size 1", kinds[0.2] == {"circular"})
check("push w = -0.2: every wave's tick is hyperbolic", kinds[-0.2] == {"hyperbolic"})
check("no pull: every wave's tick is the dual turn", kinds[0.0] == {"dual"})

# 6. round 2
from fractions import Fraction as Fr


def cubic_ring(x, y):
    N = len(x)
    return [2 * x[i] - y[i] + (x[(i + 1) % N] - x[i]) ** 3 + (x[i - 1] - x[i]) ** 3 for i in range(N)]


def cubic_back(x, nxt):  # run the same tick backwards: before = 2 now - next + pull(now)
    N = len(x)
    return [2 * x[i] - nxt[i] + (x[(i + 1) % N] - x[i]) ** 3 + (x[i - 1] - x[i]) ** 3 for i in range(N)]


good = True
for _ in range(100):
    x = [random.randint(-3, 3) for _ in range(7)]; y = [random.randint(-3, 3) for _ in range(7)]
    good &= cubic_back(x, cubic_ring(x, y)) == y
check("keeping information: a cubic pull's tick is undone exactly (100 random rings)", good)

N = 21
y = [0] * N; x = [0] * N; x[10] = 1; y[10] = 1
reach = []
for t in range(6):
    x, y = cubic_ring(x, y), x
    reach.append(max(abs(i - 10) for i in range(N) if x[i] != 0))
check("the wall: a cubic pull still moves a bump at most one cell per tick", all(r <= t + 1 for t, r in enumerate(reach)))

k = Fr(1, 3)
op = lambda a, b: a + b + k * a * b
inv = lambda a: -a / (1 + k * a)
lift = lambda a: 1 + k * a
good = True
for _ in range(50):
    d1, d2 = Fr(random.randint(-2, 6), 5), Fr(random.randint(-2, 6), 5)
    # a random word: d1 ∘ d1 ∘ d2⁻¹ ∘ d2 ∘ d2 ... built at random
    val, a, b = Fr(0), 0, 0
    for _ in range(random.randint(1, 6)):
        pick = random.choice(["l", "r", "L", "R"])
        val = op(val, {"l": d1, "r": d2, "L": inv(d1), "R": inv(d2)}[pick])
        a += {"l": 1, "L": -1}.get(pick, 0); b += {"r": 1, "R": -1}.get(pick, 0)
    good &= lift(val) == lift(d1) ** a * lift(d2) ** b
check("dial 1/3: every built pull is lift(d1)^a · lift(d2)^b on the lift (50 random words)", good)


def strength_ring(n, x, y):
    N = len(x)
    return [2 * x[i] - y[i] + n * (x[(i + 1) % N] - 2 * x[i] + x[i - 1]) for i in range(N)]


N = 31; x = [0] * N; y = [0] * N; x[15] = 2; y[14] = y[16] = 1  # a right mover plus a left mover
exact = True
for t in range(1, 8):
    x, y = strength_ring(1, x, y), x
    exact &= x[15 - t] == 1 and x[15 + t] == 1 and sum(abs(v) for v in x) == 2
check("strength 1: a bump splits and moves exactly one cell per tick each way", exact)
x, y = [0] * N, [0] * N; x[15] = 1
for t in range(12):
    x, y = strength_ring(2, x, y), x
check("strength 2: the same bump blows up", max(abs(v) for v in x) > 10 ** 4)

# Part 7 (round 3): do the rules in hand force a pull to be a meeting?
import math
def sine_ring(w, x, y):
    N = len(x)
    return [2 * x[i] - y[i] + w * (math.sin(x[(i + 1) % N] - x[i]) + math.sin(x[i - 1] - x[i])) for i in range(N)]
random.seed(7)
N = 9
zero = back = mirror = True
for _ in range(100):
    x = [random.uniform(-2, 2) for _ in range(N)]; y = [random.uniform(-2, 2) for _ in range(N)]
    c = random.uniform(-3, 3)
    a = sine_ring(0.3, x, y)
    b = sine_ring(0.3, [v + c for v in x], [v + c for v in y])
    zero &= all(abs(b[i] - a[i] - c) < 1e-9 for i in range(N))
    z = sine_ring(0.3, a, x)  # run on: next-next
    prev = [2 * a[i] - z[i] + 0.3 * (math.sin(a[(i + 1) % N] - a[i]) + math.sin(a[i - 1] - a[i])) for i in range(N)]
    back &= all(abs(prev[i] - x[i]) < 1e-9 for i in range(N))
    m = lambda v: [v[(-i) % N] for i in range(N)]
    mirror &= all(abs(u - v) < 1e-9 for u, v in zip(sine_ring(0.3, m(x), m(y)), m(a)))
check("sine sync (Kuramoto-type agreement) keeps the frame's own zero (100 random rings of 9)", zero)
check("its tick is undone exactly by running it backwards", back)
check("it favours neither neighbour (mirror the ring, the tick mirrors)", mirror)
x = [0.0] * 31; y = [0.0] * 31; x[15] = 1.0
reach = []
for t in range(6):
    x, y = sine_ring(0.3, x, y), x
    reach.append(max([abs(i - 15) for i in range(31) if abs(x[i]) > 0] or [0]))
check("it stays inside the wall: one cell per tick at most", all(r <= t + 1 for t, r in enumerate(reach)))
s = lambda d: math.sin(d)
check("but it isn't a meeting: sin(1) + sin(1) != sin(2), so it isn't a whole-number mix", abs(2 * s(1) - s(2)) > 0.1)

# Part 8 (round 4): rates or phases?
def lin_ring(w, x, y):
    N = len(x)
    return [2 * x[i] - y[i] + w * ((x[(i + 1) % N] - x[i]) + (x[i - 1] - x[i])) for i in range(N)]
random.seed(8)
N = 9
zero = back = mirror = True
for _ in range(100):
    x = [random.uniform(-2, 2) for _ in range(N)]; y = [random.uniform(-2, 2) for _ in range(N)]
    c = random.uniform(-3, 3)
    a = lin_ring(0.3, x, y)
    b = lin_ring(0.3, [v + c for v in x], [v + c for v in y])
    zero &= all(abs(b[i] - a[i] - c) < 1e-9 for i in range(N))
    z = lin_ring(0.3, a, x)
    prev = [2 * a[i] - z[i] + 0.3 * ((a[(i + 1) % N] - a[i]) + (a[i - 1] - a[i])) for i in range(N)]
    back &= all(abs(prev[i] - x[i]) < 1e-9 for i in range(N))
    m = lambda v: [v[(-i) % N] for i in range(N)]
    mirror &= all(abs(u - v) < 1e-9 for u, v in zip(lin_ring(0.3, m(x), m(y)), m(a)))
check("a linear rate sync passes the same rules (own zero, undo, mirror; 100 random rings), so the rules pick neither form",
      zero and back and mirror)
T = 2 * math.pi
ds = [random.uniform(-4, 4) for _ in range(200)]
check("a pull added to a phase must repeat every full turn: sine does", all(abs(math.sin(d + T) - math.sin(d)) < 1e-9 for d in ds))
check("a linear pull doesn't, so phase sync is never linear (phase_pull_not_linear)", all(abs((d + T) - d) > 6 for d in ds))
check("near agreement sine is linear to first order: |sin d - d| <= |d|^3/6 for |d| < 0.3",
      all(abs(math.sin(d) - d) <= abs(d) ** 3 / 6 + 1e-15 for d in [random.uniform(-0.3, 0.3) for _ in range(200)]))
n = 12
check("on a clock of 12 grains a phase meeting a*d mod 12 repeats every full turn (built_phase)",
      all((a * (d + n)) % n == (a * d) % n for a in range(-3, 4) for d in range(-30, 30)))

# Round 12: axiom 6 on every dial. Whole numbers on dial k are the multiples of a step g, negative ones by the undo;
# exact fractions, every k and g in a small range with 1 + k*g not 0, 1 or -1 (the pole, no step, the reflection).
from fractions import Fraction
def meet(k, a, b):
    return a + b + k * a * b
def undo(k, a):
    return Fraction(-a) / (1 + k * a)
def multiple(k, g, n):
    a = Fraction(0)
    step = Fraction(g) if n >= 0 else undo(k, g)
    for _ in range(abs(n)):
        a = meet(k, a, step)
    return a
ok_add = ok_log = True
for k in range(-3, 4):
    for g in range(-3, 4):
        if 1 + k * g in (0, 1, -1):
            continue
        for n in range(-4, 5):
            ok_log &= 1 + k * multiple(k, g, n) == Fraction(1 + k * g) ** n
            for m in range(-4, 5):
                ok_add &= meet(k, multiple(k, g, n), multiple(k, g, m)) == multiple(k, g, n + m)
check("on every dial k in -3..3, multiples of a step add their counts, negative ones included (dialMultiple_meet, exact fractions)", ok_add)
check("and 1 + k*a_n = (1 + k*g)^n for every whole n, so the dial's steps are its log", ok_log)
check("the reflection 1 + k*g = -1 (k = 2, g = -1) is its own undo, so its multiples are only {0, g}",
      meet(2, -1, -1) == 0)
check("on dial 2 with step 1 the values 0, 1, 4, 13 are not evenly spaced (dialMultiple_evenly_spaced_iff)",
      [multiple(2, 1, n) for n in range(4)] == [0, 1, 4, 13])

print("ALL PASS" if ok else "SOME FAIL")
