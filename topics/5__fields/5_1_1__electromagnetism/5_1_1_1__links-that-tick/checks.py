"""Checks for 5.1.1.1 that don't rest on the Lean proof: whole numbers, fractions and small grids. A few seconds.
Run through tools/run_checks.py. The result of each line is either worked out by another road or can fail."""
import itertools, json, math, pathlib, random
from fractions import Fraction as F
import numpy as np

random.seed(1); rng = np.random.default_rng(1); out = []; results = {}


def say(name, ok, text):
    out.append(f"{'PASS' if ok else 'FAIL'} {name}: {text}"); print(out[-1], flush=True); results[name] = bool(ok)


def step(x, i, n, k=1):
    y = list(x); y[i] = y[i] + k if n is None else (y[i] + k) % n
    return tuple(y)


def squares(x, i, d, n):
    """The ways round the link (x, i), each as signed links: the one side, then the other, for each direction across."""
    for j in range(d):
        if j != i:
            b = step(x, j, n, -1)
            yield (j, 1), [((x, j), 1), ((step(x, j, n), i), 1), ((step(x, i, n), j), -1)]
            yield (j, -1), [((b, j), -1), ((b, i), 1), ((step(b, i, n), j), 1)]


def null_dim(rows, width):
    """Dimension of what solves rows . w = 0, by elimination modulo a large prime."""
    p = 2_147_483_629; rows = [[v % p for v in r] for r in rows]; rank = 0
    for c in range(width):
        hit = next((r for r in range(rank, len(rows)) if rows[r][c]), None)
        if hit is None: continue
        rows[rank], rows[hit] = rows[hit], rows[rank]; inv = pow(rows[rank][c], -1, p); rows[rank] = [v * inv % p for v in rows[rank]]
        for r in range(len(rows)):
            if r != rank and rows[r][c]:
                f = rows[r][c]; rows[r] = [(a - f * b) % p for a, b in zip(rows[r], rows[rank])]
        rank += 1
    return width - rank


def numbers_left(d, n):
    """How many numbers a straight pull on one link has, after neighbors only, own zero, and no special direction."""
    x, i = (0,) * d, 0; near = {(x, i): 0}
    for _, way in squares(x, i, d, n):
        for l, _ in way: near.setdefault(l, len(near))
    w = len(near); points = sorted({p for (a, j) in near for p in (a, step(a, j, n))})
    own = [[0] * w for _ in points]
    for (a, j), k in near.items(): own[points.index(step(a, j, n))][k] += 1; own[points.index(a)][k] -= 1
    def same(move):                       # the weights don't notice a symmetry that keeps the link
        rows = []
        for (a, j), k in near.items():
            l, sign = move(a, j); r = [0] * w; r[k] += 1; r[near[l]] -= sign; rows.append(r)
        return rows
    wrap = (lambda v: v) if n is None else (lambda v: v % n)
    alike = []
    for j in range(1, d):
        def mirror(a, k, j=j):
            b = list(a); b[j] = wrap(-b[j])
            return ((step(tuple(b), j, n, -1), k), -1) if k == j else ((tuple(b), k), 1)
        alike += same(mirror)
        for m in range(j + 1, d):
            def swap(a, k, j=j, m=m):
                b = list(a); b[j], b[m] = b[m], b[j]; return (tuple(b), {j: m, m: j}.get(k, k)), 1
            alike += same(swap)
    return w, null_dim(own, w), null_dim(own + alike, w)


# N. Counting by elimination, with no use of the theorem: what is left to choose in a straight pull.
table = {(d, n): numbers_left(d, n) for d, n in [(1, None), (2, None), (3, None), (4, None), (2, 3), (3, 3), (3, 4), (3, 5), (4, 3)]}
say("N1", all(v == (1 + 6 * (d - 1), 2 * (d - 1), 1 if d > 1 else 0) for (d, n), v in table.items()),
    "numbers in a straight pull: near links, then own zero, then no special direction. " + "; ".join(f"{d} directions{'' if n is None else f', {n} round'}: {a}, {b}, {c}" for (d, n), (a, b, c) in table.items()))
two = {d: numbers_left(d, 2) for d in (2, 3)}
say("N2", all(v[1] > d - 1 for d, v in two.items()) and [v[2] for v in two.values()] == [1, 1],
    "two points round: the far links on both sides are one link, and a loop of two links goes round the grid. " + "; ".join(f"{d} directions: {a}, {b}, {c}" for d, (a, b, c) in two.items())
    + ". One number is left here too, but the theorem's proof doesn't cover it")


def grid(d, n, value): return {(x, i): value() for x in itertools.product(range(n), repeat=d) for i in range(d)}
def pull(A, l, d, n, bend=lambda v: v): return sum(bend(sum(s * A[m] for m, s in way) - A[l]) for _, way in squares(*l, d, n))
def tick(b, A, d, n, s, bend=lambda v: v): return {l: 2 * A[l] - b[l] + s * pull(A, l, d, n, bend) for l in A}
def count(m, d, n): return {x: sum(m[x, i] - m[step(x, i, n, -1), i] for i in range(d)) for x in itertools.product(range(n), repeat=d)}
def square(A, x, i, j, n): return A[x, i] + A[step(x, i, n), j] - A[step(x, j, n), i] - A[x, j]
def kept(now, before, d, n, s): return 2 * sum((now[l] - before[l]) ** 2 for l in now) + s * sum(square(now, x, i, j, n) * square(before, x, i, j, n) for x in itertools.product(range(n), repeat=d) for i in range(d) for j in range(d))
def whole(): return F(random.randint(-9, 9))

# C. The count and the squares, over several ticks, in exact fractions; a bent pull as the one that should fail where it should.
ok_count = ok_kept = bent_count = True; bent_kept = False
for d, n, s in [(2, 3, F(2, 5)), (3, 3, F(1, 3)), (3, 2, F(1, 7)), (2, 1, F(1, 2))]:
    b, a = grid(d, n, whole), grid(d, n, whole); c0, k0 = count({l: a[l] - b[l] for l in a}, d, n), kept(a, b, d, n, s); bb, ba = b, a
    for _ in range(4):
        b, a = a, tick(b, a, d, n, s)
        ok_count &= count({l: a[l] - b[l] for l in a}, d, n) == c0; ok_kept &= kept(a, b, d, n, s) == k0
    for _ in range(2):
        bb, ba = ba, tick(bb, ba, d, n, s, lambda v: v ** 3)
        bent_count &= count({l: ba[l] - bb[l] for l in ba}, d, n) == c0; bent_kept |= kept(ba, bb, d, n, s) != k0
say("C1", ok_count and bent_count, "the count at every point is the same after every tick, on grids one, two and three points round, and with each leftover cubed as well")
say("C2", ok_kept and bent_kept, "the squares are kept after every tick, and with each leftover cubed they aren't")

# W. Each square's leftover ticks as a clock: toward the same square one step over.
ok = True
for d, n, s in [(2, 4, F(1, 3)), (3, 3, F(2, 7))]:
    b, a = grid(d, n, whole), grid(d, n, whole); c = tick(b, a, d, n, s)
    for x in itertools.product(range(n), repeat=d):
        for i in range(d):
            for j in range(d):
                f = square(a, x, i, j, n)
                ok &= square(c, x, i, j, n) == 2 * f - square(b, x, i, j, n) + s * sum(square(a, step(x, k, n, e), i, j, n) - f for k in range(d) for e in (1, -1))
say("W1", ok, "what is left over round every square goes on as it went, and is pulled toward the same square one step over, each way in each direction")

# M. Ways of shaking, by plane waves: how many, and how fast long ripples go. Speed in cells a tick.
def curls(k, s):
    f = np.array([np.exp(1j * q) - 1 for q in k]); return np.linalg.eigvalsh(s * ((abs(f) ** 2).sum() * np.eye(len(k)) - np.outer(f, f.conj())))
ways = {d: [int((curls(rng.uniform(.2, 1, d), .1) > 1e-9).sum()) for _ in range(5)] for d in (2, 3, 4)}
speed = max(abs(2 * math.asin(math.sqrt(curls(q * np.array(u) / np.linalg.norm(u), .25)[-1]) / 2) / q - .5) for q in (1e-3,) for u in ((1, 0, 0), (1, 1, 0), (1, 2, 3)))
say("M1", all(set(v) == {d - 1} for d, v in ways.items()) and speed < 1e-6, f"a ripple shakes in {ways[2][0]}, {ways[3][0]}, {ways[4][0]} ways in 2, 3, 4 directions. Long ripples go at the root of the strength whichever way they run, within {speed:.0e}: the clocks' own top speed, if the strengths are the same")
top = {d: max(curls(k, 1.)[-1] for k in itertools.product((0, math.pi / 2, math.pi), repeat=d)) for d in (2, 3)}
say("M2", all(abs(top[d] - 4 * d) < 1e-9 for d in top), "the sharpest ripple needs strength times 4 times the number of directions to be at most 4, or it runs away: at most a half in two directions, a third in three, as for clocks")

# K. What each condition is for: a rule with all the others, tried on the endless sheet round one link, or on a small grid.
def order_hidden(rule, links, tries=200, modulus=None):
    """N used near and far on one table: the two orders. rule reads (before, {link: value})."""
    for _ in range(tries):
        reads = [None] + links; T = {(a, b): random.randint(-3, 3) for a in reads for b in reads}
        N = lambda w: rule(w[None], {l: w[l] for l in links})
        one = N({b: N({a: T[a, b] for a in reads}) for b in reads}); two = N({a: N({b: T[a, b] for b in reads}) for a in reads})
        if (one - two) % modulus if modulus else one != two: return False
    return True
d, n = 2, None; me = ((0, 0), 0); ways2 = [w for _, w in squares(*me, d, n)]; links = [me] + sorted({l for w in ways2 for l, _ in w})
left = lambda A: [sum(s * A[l] for l, s in w) - A[me] for w in ways2]
go = lambda b, A: 2 * A[me] - b
say("K1", order_hidden(lambda b, A: go(b, A) + 2 * sum(left(A)), links) and not order_hidden(lambda b, A: go(b, A) + sum(v ** 3 for v in left(A)), links) and not order_hidden(lambda b, A: go(b, A) + sum(abs(v) for v in left(A)), links),
    "a hidden order: the straight pull hides it, each leftover cubed shows it, and so do sizes without signs")
say("K2", order_hidden(lambda b, A: max(b, A[me]), links) and order_hidden(lambda b, A: A[me] + sum(left(A)), links), "own motion: the larger of before and now hides its order and keeps its own zero, and so does a link that forgets how it went. Neither goes on as it went")
say("K3", order_hidden(lambda b, A: go(b, A) + sum(A[((0, e), 0)] - A[me] for e in (1, -1)), links), "own zero: the clocks' plain pull, toward the links beside it, hides its order. It changes with new zeros (the test file has the numbers)")
z4 = lambda b, A: (go(b, A) + sum(left(A)) + 2) % 4
say("K4", order_hidden(z4, links, modulus=4) and (-2) % 4 == 2, "half a round: with four steps to the round, a rest of 2 hides its order and is its own reverse")
bent4 = lambda b, A: (go(b, A) + 2 * left(A)[0] * left(A)[1]) % 4
say("K5", order_hidden(bent4, links, modulus=4), "and there a bent pull passes too: twice the product of the two leftovers. It looks the same in every mirror, since 2 is its own reverse")

# L. Links alone: let clocks' hands, read against the same zeros, pull on the links, and the links on them.
def both(hb, h, b, A, n, s, w, c):
    gap = {l: h[step(l[0], l[1], n)] - h[l[0]] - A[l] for l in A}
    return ({x: 2 * h[x] - hb[x] + c * sum(gap[x, i] - gap[step(x, i, n, -1), i] for i in range(2)) for x in h}, {l: 2 * A[l] - b[l] + s * pull(A, l, 2, n) + w * gap[l] for l in A})
n, s, w, c = 3, F(1, 4), F(1, 10), F(1, 4); hands = lambda f: {x: f(x) for x in itertools.product(range(n), repeat=2)}
hb, h, b, A, z = hands(lambda x: whole()), hands(lambda x: whole()), grid(2, n, whole), grid(2, n, whole), hands(lambda x: whole())
gz = {(x, i): z[step(x, i, n)] - z[x] for x in z for i in range(2)}; moved = lambda p, q: {k: p[k] + q[k] for k in p}
H, L = both(hb, h, b, A, n, s, w, c); H2, L2 = both(moved(hb, z), moved(h, z), moved(b, gz), moved(A, gz), n, s, w, c)
hb = h = hands(lambda x: F(0)); b = A = {l: F(l[1] == 0) for l in A}; seen = []
for _ in range(20): (hb, h), (b, A) = (lambda r: ((h, r[0]), (A, r[1])))(both(hb, h, b, A, n, s, w, c)); seen.append(A[(0, 0), 0])
say("L1", H2 == moved(H, z) and L2 == moved(L, gz) and min(seen) < -F(9, 10) and all(v == 0 for v in h.values()), f"links alone is a condition by itself: with clocks' hands let in, and pulling on the links, new zeros still go unnoticed, and an even turn of 1 swings back, to {float(min(seen)):.2f} within twenty ticks. That is a weight")

pathlib.Path("results.json").write_text(json.dumps({"passed": sum(results.values()), "of": len(results), "results": results}, indent=1) + "\n")
print(f"{sum(results.values())} of {len(results)} pass")
pathlib.Path("checks_output.txt").write_text("\n".join(out) + f"\n{sum(results.values())} of {len(results)} pass\n")
raise SystemExit(0 if all(results.values()) else 1)
