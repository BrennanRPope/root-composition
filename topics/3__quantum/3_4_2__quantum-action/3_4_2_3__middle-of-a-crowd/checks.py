"""3.4.2.3: does a clock go where its arrows line up? Three meanings of "goes", tried in numbers, and the Lean statements from their plain words. Checks E1 to E6 are exact: whole numbers, and arrows as numbers modulo a prime, where u comes home after N turns.
N1 to N4 use ordinary computer numbers."""
import cmath, json, math, os, random
from itertools import product
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
rng = random.Random(1228)
out, results = [], {}
def check(name, ok, note):
    results[name] = bool(ok); out.append(f"{'PASS' if ok else 'MISS'}  {name}: {note}"); print(out[-1], flush=True)

def ring(N, p):  # an arrow u modulo p that comes home after N turns
    g = next(g for g in range(2, p) if len({pow(g, k, p) for k in range(p - 1)}) == p - 1)
    return pow(g, (p - 1) // N, p)
def solve(M, v, N):  # M x = v modulo a prime N; None if there isn't just one answer
    n = len(v); A = [[a % N for a in r] + [b % N] for r, b in zip(M, v)]
    for c in range(n):
        k = next((r for r in range(c, n) if A[r][c]), None)
        if k is None: return None
        A[c], A[k] = A[k], A[c]; inv = pow(A[c][c], -1, N); A[c] = [a * inv % N for a in A[c]]
        for r in range(n):
            if r != c: A[r] = [(a - A[r][c] * b) % N for a, b in zip(A[r], A[c])]
    return [r[n] for r in A]

# A history: places x[0..T], ends held. Action: steps squared, less a tie s to a still partner, plus twice a steady pull g. Its tick: next = 2 now - before - s now + g.
def cost(x, s, g): return sum((b - a) ** 2 for a, b in zip(x, x[1:])) - sum(s * y * y - 2 * g * y for y in x[1:-1])
def balanced(a, c, T, s, g, N):
    M = [[(2 - s) * (i == j) - (abs(i - j) == 1) for j in range(T - 1)] for i in range(T - 1)]
    v = [-g + a * (i == 0) + c * (i == T - 2) for i in range(T - 1)]
    m = solve(M, v, N)
    return None if m is None else [a, *m, c]

# E1. All paths between two events, every event of the path at once.
N, p, T = 7, 29, 4; u = ring(N, p)
same = tried = wrong = 0
for s, g in product(range(-2, 3), range(3)):
    if balanced(0, 0, T, s, 0, N) is None: continue
    crowd = sum(pow(u, cost([0, *h, 0], s, 0) % N, p) for h in product(range(N), repeat=T - 1)) % p
    for a, c in product(range(N), repeat=2):
        all_paths = sum(pow(u, cost([a, *h, c], s, g) % N, p) for h in product(range(N), repeat=T - 1)) % p
        x = balanced(a, c, T, s, g, N); tried += 1
        same += all_paths == pow(u, cost(x, s, g) % N, p) * crowd % p and crowd != 0
        y = list(x); y[2] += 1
        wrong += all_paths == pow(u, cost(y, s, g) % N, p) * crowd % p
check("E1 all paths together", same == tried and wrong < tried // 3, f"{tried} pairs of ends, {N ** (T - 1)} paths each, with a tie and a steady pull: the sum of all arrows is the balanced path's arrow times one number that doesn't know the ends. With one event moved by a step it holds for {wrong} of {tried}")

# E2. Meaning G1: is the sum over the paths through one place larger at the balanced place? Size squared of a sum = the sum times the sum of the arrows turned back.
flat = cases = 0
for s, g in product(range(-2, 3), range(3)):
    for t in (1, 2, 3):
        sizes = set()
        for b in range(N):
            hs = [h for h in product(range(N), repeat=T - 1) if h[t - 1] == b]
            costs = [cost([1, *h, 3], s, g) % N for h in hs]
            sizes.add(sum(pow(u, k, p) for k in costs) * sum(pow(u, -k % N, p) for k in costs) % p)
        # the pieces on either side of the held event must have one balanced path each
        if all(q < 2 or balanced(0, 0, q, s, 0, N) for q in (t, T - t)): cases += 1; flat += len(sizes) == 1
check("E2 miss: the largest sum through a place", flat == cases > 20, f"{cases} cases: the sum over the paths through a place has the same size for every place. So this meaning singles out nothing")

# E3. Meaning G3: a crowd with a middle. Any crowd that is even about a place, set off with a push, against the same crowd left at rest.
def on(psi, s, g, N, p, u, last):  # one step for all places; the tie and pull act at the moment reached, unless it is the last
    new = [sum(psi[x] * pow(u, (y - x) ** 2 % N, p) for x in range(N)) % p for y in range(N)]
    return new if last else [v * pow(u, (-s * y * y + 2 * g * y) % N, p) % p for y, v in enumerate(new)]
def after(psi, T, s, g, N, p, u):
    for t in range(T): psi = on(psi, s, g, N, p, u, t == T - 1)
    return psi
N, p = 31, 311; u = ring(N, p); ok = even = fooled = runs = 0
for _ in range(60):
    s, g, T = rng.randint(-2, 3), rng.randint(-3, 3), rng.randint(2, 9)
    half = [rng.randrange(p) for _ in range(N // 2 + 1)]
    rest = [half[min(k, N - k)] for k in range(N)]
    x = [rng.randrange(N), rng.randrange(N)]
    for _ in range(T - 1): x.append((2 * x[-1] - x[-2] - s * x[-1] + g) % N)
    start = [0] * N
    for h in range(N): start[(x[0] + h) % N] = rest[h] * pow(u, 2 * (x[1] - x[0]) * h % N, p) % p
    final, still = after(start, T, s, g, N, p, u), after(rest, T, s, 0, N, p, u)
    def moved(end, before): return all(final[(end + h) % N] == still[h] * pow(u, (cost(x, s, g) + 2 * (end - before) * h) % N, p) % p for h in range(N))
    runs += 1; ok += moved(x[T], x[T - 1]); even += all(still[h] == still[-h % N] for h in range(N)); fooled += moved((x[T] + 1) % N, x[T - 1]) or moved(x[T], x[T - 1] + 1)
check("E3 a crowd with a middle", ok == even == runs and fooled == 0, f"{runs} crowds drawn at random, even about a place and set off with a push, on {N} places, up to 9 steps, with a tie and a steady pull: the middle keeps the tick at every step, exactly, whatever the crowd's shape. The crowd at rest stays even about its place")

# E4. The Lean statement from its plain words: two clocks that pull each other, each with a rest, a crowd of arrows over both readings. Tick by tick.
N, p = 7, 29; u = ring(N, p); ok = runs = fooled = lopsided = 0; P = list(product(range(N), repeat=2))
def one_tick(psi, w, r):
    psi = {(a, b): v * pow(u, (-w * (a - b) ** 2 + 2 * (r[0] * a + r[1] * b)) % N, p) % p for (a, b), v in psi.items()}
    return {(c, d): sum(v * pow(u, ((c - a) ** 2 + (d - b) ** 2) % N, p) for (a, b), v in psi.items()) % p for c, d in P}
def is_even(psi, m, step):
    level = lambda h, k: psi[(m[0] + h) % N, (m[1] + k) % N] * pow(u, -2 * (step[0] * h + step[1] * k) % N, p) % p
    return all(level(h, k) == level(-h, -k) for h, k in P)
for _ in range(25):
    w, r = rng.randint(-2, 3), (rng.randint(-2, 2), rng.randint(-2, 2)); x = [[rng.randrange(N), rng.randrange(N)] for _ in range(2)]
    rest = {}
    for a, b in P: rest[a, b] = rest.get((-a % N, -b % N), rng.randrange(p))
    step = [x[1][k] - x[0][k] for k in (0, 1)]
    psi = {((x[1][0] + h) % N, (x[1][1] + k) % N): rest[h, k] * pow(u, 2 * (step[0] * h + step[1] * k) % N, p) % p for h, k in P}
    for t in range(5):
        (a0, b0), (a, b) = x[-2:]; x.append([2 * a - a0 + r[0] + w * (b - a), 2 * b - b0 + r[1] + w * (a - b)])
        psi = one_tick(psi, w, r); m, step = x[-1], [x[-1][k] - x[-2][k] for k in (0, 1)]; runs += 1
        ok += is_even(psi, m, step); fooled += is_even(psi, [m[0] + 1, m[1]], step) or is_even(psi, m, [step[0], step[1] + 1])
check("E4 two clocks that pull each other", ok == runs and fooled == 0, f"{runs} ticks of crowds drawn at random over both readings, each clock with a rest: even about what the clocks show, slanted by the step just made. A middle one place off, or a step one off, fails every time")

# E5. Least action, on the same line, for a thrown ball: what a whole path between the same ends costs more than the balanced one is what the change costs by itself, a sum of squares. And many parts: the middle of K parts.
x = [0]; v = 6
for _ in range(4): x.append(x[-1] + v); v -= 3   # a ball thrown up, pull -3
least = all(cost([0, *h, x[4]], 0, -3) - cost(x, 0, -3) == cost([a - b for a, b in zip([0, *h, x[4]], x)], 0, 0) for h in product(range(-4, 14), repeat=3))
parts = True
for _ in range(200):
    K = rng.randint(2, 6); d = [rng.randint(-9, 9) for _ in range(K)]
    parts &= K * sum(a * a for a in d) == sum(d) ** 2 + sum((d[i] - d[j]) ** 2 for i in range(K) for j in range(i))
check("E5 a thrown ball, and many parts", least and parts, f"ball at {x}: each of {18 ** 3 - 1} other whole paths costs more, by just what the change costs by itself, which is a sum of squares; K times the steps squared of K parts is the square of their steps added, and the gaps between them")

# E6. Can a crowd vanish, or have more than one middle? One clock with a tie s, on rings of an odd and an even number of places.
def lost(N, p, u, s):  # how many kinds of crowd a tick takes to nought: places less the rank of the tick, modulo p
    A = [[pow(u, ((y - x) ** 2 - s * x * x) % N, p) for x in range(N)] for y in range(N)]; rank = 0
    for c in range(N):
        k = next((r for r in range(rank, N) if A[r][c]), None)
        if k is None: continue
        A[rank], A[k] = A[k], A[rank]; inv = pow(A[rank][c], -1, p)
        for r in range(rank + 1, N): A[r] = [(a - A[r][c] * inv * b) % p for a, b in zip(A[r], A[rank])]
        rank += 1
    return N - rank
def middles(psi, N, p, u):  # places about which the crowd is even, each with its slant
    return {(m, step) for m in range(N) for step in range(N) if all((psi[(m + h) % N] * pow(u, -2 * step * h % N, p) - psi[(m - h) % N] * pow(u, 2 * step * h % N, p)) % p == 0 for h in range(N))}
odd, even_ring = ((7, 29), (9, 19), (15, 31)), ((6, 7), (8, 17), (12, 13))
keeps = all(lost(N, p, ring(N, p), s) == 0 for N, p in odd for s in (0, 1, 2)); halves = all(lost(N, p, ring(N, p), s) == N // 2 for N, p in even_ring for s in (0, 1, 2))
slow = lost(9, 19, pow(ring(9, 19), 3, 19), 0)  # a turn that comes home three times on nine places
one = two = 0
for (N, p), many in [(q, False) for q in odd] + [(q, True) for q in even_ring]:
    u = ring(N, p)
    for _ in range(20):
        half = [rng.randrange(1, p) for _ in range(N // 2 + 1)]; m, step = rng.randrange(N), rng.randrange(N); psi = [0] * N
        for h in range(N): psi[(m + h) % N] = half[min(h, N - h)] * pow(u, 2 * step * h % N, p) % p
        now, then = middles(psi, N, p, u), middles(on(psi, 0, 0, N, p, u, True), N, p, u)
        places, later = {q for q, _ in now}, {q for q, _ in then}
        if many: two += len(places) >= 2 and {(q + N // 2) % N for q in places} == places and len(later) >= 2
        else: one += len(now) == len(then)
single = [len(middles(psi, 7, 29, ring(7, 29))) for psi in ([1] + [0] * 6, on([1] + [0] * 6, 0, 0, 7, 29, ring(7, 29), True))] == [7, 7]  # one place with every slant, then every place with one
nothing = on([1, 1], 0, 0, 2, 3, 2, True) == [0, 0]
check("E6 can the crowd vanish", keeps and halves and slow and one == two == 60 and single and nothing, "on 7, 9 and 15 places no crowd vanishes, and there are as many middles after a tick as before, each counted with its slant. On 6, 8 and 12 places a tick takes half of all kinds of crowd to nought, and a crowd with a middle always has a second one, half way round. "
      f"On 9 places with a turn that comes home after 3, a tick loses {slow} of 9 kinds")

# N1. Meaning G2: how wide is the crowd that gives the whole sum? One event between two still ones, M steps of action to a whole turn. A window fades out, so that it has no edge.
def window(arrow, centre, width, reach):
    n = np.arange(-reach, reach + 1); return np.sum(arrow(n) * np.exp(-((n - centre) / width) ** 4))
rows = []
for M in (64, 256, 1024, 4096):
    arrow = lambda n: np.exp(2j * np.pi * ((n * n) % M) / M); whole = cmath.sqrt(1j * M / 2)
    need = next(w for w in range(1, 4000) if all(abs(window(arrow, 0, W, 5 * W) - whole) < .05 * abs(whole) for W in (w, w + 1, w + 2)))
    off = abs(window(arrow, 2 * need, need, 10 * need)) / abs(whole)
    agree = 2 * math.isqrt(M // 4) + 1
    copy = abs(window(arrow, M // 2, need, M + 5 * need)) / abs(whole)
    rows.append((M, agree, need, off, copy))
halves = all(1.8 < b[2] / a[2] < 2.2 for a, b in zip(rows, rows[1:]))
check("N1 how near is near", halves and all(r[3] < .25 for r in rows), "; ".join(f"{M} to a turn: {a} places agree to a quarter turn, a window of {n} either way gives the whole to 5 percent, the same window two widths off gives {100 * o:.0f} percent" for M, a, n, o, _ in rows) + ". Four times the turn halves the spread")
check("N2 miss: other places line up too", all(.9 < r[4] < 1.1 for r in rows), "at half as many places off as there are steps of action to a turn, the push left over is a whole turn for each place, and a window there gives " + ", ".join(f"{100 * r[4]:.0f}" for r in rows) + " percent of the whole. A grating")

# N3. Bends: slide a fading window along the crossings. Where is the sum of its arrows largest? Against the place where the pushes match.
def slide(f, lo, hi, turns, bend):
    n = 24001; xs = np.linspace(lo, hi, n); a = np.exp(2j * np.pi * turns * f(xs)); w = 1.5 / math.sqrt(turns * abs(bend))
    cs = np.linspace(lo + 2.5 * w, hi - 2.5 * w, 1201); sums = [abs(np.sum(a * np.exp(-((xs - c) / w) ** 4))) for c in cs]
    return cs[int(np.argmax(sums))], w
def level(f, lo, hi):  # where the pushes match, by halving
    d = lambda x: f(x + 1e-5) - f(x - 1e-5); up = d(hi) > d(lo)
    for _ in range(60):
        m = (lo + hi) / 2; lo, hi = (lo, m) if (d(m) > 0) == up else (m, hi)
    return m
hyp = np.hypot
bends = {"light into water": (lambda x: 3 * hyp(3, x) + 4 * hyp(4, 7 - x), -4, 12),
         "a tight mirror, the longest route": (lambda a: hyp(4 * np.sin(a) + 4, -1 + 4 * np.cos(a)) + hyp(4 * np.sin(a) - 4, -1 + 4 * np.cos(a)), -1.2, 1.2),
         "a moving clock, most ticks": (lambda x: -np.sqrt(100 - x * x) - np.sqrt(64 - (9 - x) ** 2), 1.2, 9.8),
         "a clock that may rise where clocks run faster, most ticks": (lambda y: -(1 + .02 * y) * 2 * np.sqrt(25 - y * y), -4.5, 4.5)}
notes, good = [], True
for name, (f, lo, hi) in bends.items():
    b = level(f, lo, hi); bend = (f(b + 1e-3) - 2 * f(b) + f(b - 1e-3)) / 1e-6
    seen = [(slide(f, lo, hi, k, bend)) for k in (10, 40, 160)]
    good &= all(abs(c - b) < .25 * w for c, w in seen); notes.append(f"{name}: matched at {b:.3f}, the arrows pick {seen[0][0]:.3f}, {seen[1][0]:.3f}, {seen[2][0]:.3f}")
check("N3 bends, for 10, 40 and 160 turns to a unit", good, "; ".join(notes))

# N4. A pull that isn't straight. The middle of the crowd against the tick, for more and more turn. Fine steps; force -x - x^2/4 (for each unit of mass).
def drift(turn):
    n, L = 4096, 8.; X = (np.arange(n) - n / 2) * (2 * L / n); k = 2 * np.pi * np.fft.fftfreq(n, 2 * L / n); dt = .004
    psi = np.exp(-turn * (X - 1) ** 2 / 2).astype(complex); V = X ** 2 / 2 + X ** 3 / 12 + np.maximum(-X - 3.2, 0) ** 4
    ev, ek = np.exp(-1j * turn * V * dt / 2), np.exp(-1j * k * k / (2 * turn) * dt); x, v = 1., 0.; force = lambda x: -x - x * x / 4; far = 0
    for _ in range(1000):
        psi = ev * np.fft.ifft(ek * np.fft.fft(ev * psi)); v += force(x) * dt / 2; x += v * dt; v += force(x) * dt / 2
        far = max(far, abs(np.sum(X * abs(psi) ** 2) / np.sum(abs(psi) ** 2) - x))
    return far
d = [drift(k) for k in (25, 100, 400)]
check("N4 a pull that isn't straight: near, not exact", all(3.4 < a / b < 4.6 for a, b in zip(d, d[1:])), f"the middle strays from the tick by up to {d[0]:.4f}, {d[1]:.4f}, {d[2]:.4f} for 25, 100, 400 radians to a unit: four times the turn, a quarter of the straying")

# N5. The zigzags at light speed (4.1.7.4), going on 4/5, a turn 3i/5. Through which middle place is the sum largest?
def spread(n, way):
    c, s = .8, .6j; R, L = {}, {}
    (R if way else L)[0] = 1
    for _ in range(n):
        R2, L2 = {}, {}
        for q in set(R) | set(L):
            r, l = R.get(q, 0), L.get(q, 0)
            R2[q + 1] = R2.get(q + 1, 0) + c * r + s * l; L2[q - 1] = L2.get(q - 1, 0) + s * r + c * l
        R, L = R2, L2
    return R, L
n = 40; fro = spread(n, True); to = [spread(n, w) for w in (True, False)]
def through(q):  # in going right, to the middle place, home going right
    back = lambda way: to[way == 0][0].get(-q, 0)
    return abs(fro[0].get(q, 0) * back(1) + fro[1].get(q, 0) * back(0))
size = {q: through(q) for q in range(-n, n + 1, 2)}; top = max(size, key=size.get)
check("N5 miss: the largest sum on the tiles", abs(top) > n // 4, f"{n} steps out and {n} home: the sum is largest through the place {abs(top)} steps astray, {size[top] / size[0]:.1f} times that through the straight path's place")

text = "\n".join(out) + f"\n{sum(results.values())}/{len(results)} pass\n"
open(os.path.join(HERE, "checks_output.txt"), "w").write(text); json.dump(results, open(os.path.join(HERE, "results.json"), "w"), indent=1); print(text.splitlines()[-1])
