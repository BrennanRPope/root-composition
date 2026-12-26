"""3.3.3.4.25: can clock readings still give a strand's arrow after someone looks? Exact fractions, and whole numbers counting by five."""
import itertools, json, os, random
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
random.seed(1)
out, results = [], {}


def check(name, ok, note):
    results[name] = bool(ok)
    out.append(f"{'PASS' if ok else 'MISS'}  {name}: {note}")


STRENGTHS = [(1, 1), (2, 1), (1, 2), (3, 1)]      # (k, m): the pull's strength is m^2 of m^2 + k^2


def parts(k, m): return F(m * m), F(k * k), F(k * m)


def turn(A, S, a, b, t):
    """One tick of the arrows of 3.3.3.4.19 on a ring: along and across, shrunk back to size."""
    n, N = len(A), a + b
    return ([(b * A[j] + a * A[(j + 1) % n] + t * (S[(j + 1) % n] - S[j])) / N for j in range(n)],
            [(b * S[j] + a * S[j - 1] + t * (A[j] - A[j - 1])) / N for j in range(n)])


def tick(M, G, a, b):
    """One tick of the readings: a gap gains what one clock moved more than the other, a motion gains the pull."""
    n = len(M); g = [G[j] + M[j] - M[j - 1] for j in range(n)]
    return [M[j] + a / (a + b) * (g[(j + 1) % n] - g[j]) for j in range(n)], g


def arrow(M, G, a, b, t): return [(a + b) * x + a * g for x, g in zip(M, G)], [t * g for g in G]


def rank(rows):
    rows, r = [list(x) for x in rows], 0
    for c in range(len(rows[0])):
        p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if p is None: continue
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(r + 1, len(rows)):
            f = rows[i][c] / rows[r][c]; rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


# W1: every arrow that a value for each clock can make
found = {}
for n in (2, 3, 5, 8):
    for k, m in STRENGTHS[:3]:
        a, b, t = parts(k, m); rows = []
        for v in range(2 * n):
            x = [F(int(i == v)) for i in range(2 * n)]; before, now = x[:n], x[n:]
            gaps = [before[j] - before[j - 1] for j in range(n)]
            along, across = arrow([now[j] - before[j] for j in range(n)], gaps, a, b, t); rows.append(along + across)
        found[n, k, m] = rank(rows)
check("W1 one number short", all(r == 2 * n - 1 for (n, _, _), r in found.items()), "on rings of 2, 3, 5 and 8 clocks at three strengths, values make 3 of 4, 5 of 6, 9 of 10 and 15 of 16 independent arrows: always one missing, the total across")

# W2: one tick from one cell, then a look
closed, open_ = True, True
for k, m in STRENGTHS:
    A, S = turn([F(1)] + [F(0)] * 5, [F(0)] * 6, *parts(k, m)); closed &= sum(S) == 0; open_ &= S[0] != 0 and S[1] != 0
A, S = turn([F(1)] + [F(0)] * 5, [F(0)] * 6, *parts(1, 1))
check("W2 the look opens the stairs", closed and open_, f"ring of 6, four strengths: after a tick the parts across total nought; found in cell 0 or 1, what is left doesn't. At strength one half cell 0 has along {A[0]}, across {S[0]}, and cell 1 has along {A[1]}, across {S[1]}")

# W3: were these the world's own clocks, a look here would show next door
M, G = tick([F(1)] + [F(0)] * 5, [F(0)] * 6, F(1), F(1))
check("W3 whose clocks they are", (M[1], G[1]) != (0, 0), f"strength one half: unread, the clock next door has motion {M[1]} and gap {G[1]}; found at cell 0, both are nought. So these are the strand's own clocks, not the world's")

# W4: readings against arrows through random ticks and looks
same = True
for _ in range(200):
    n = random.randint(2, 7); a, b, t = parts(*random.choice(STRENGTHS))
    M, G = ([F(random.randint(-5, 5)) for _ in range(n)] for _ in range(2)); A, S = arrow(M, G, a, b, t)
    for _ in range(8):
        if random.random() < .6: M, G = tick(M, G, a, b); A, S = turn(A, S, a, b, t)
        else:
            kept = [random.random() < .6 for _ in range(n)]; M, G, A, S = ([x if q else F(0) for x, q in zip(v, kept)] for v in (M, G, A, S))
        same &= arrow(M, G, a, b, t) == (A, S)
check("W4 motions and gaps keep up", same, "200 random starts, 8 ticks or looks each in random order: the readings give the arrow every time")

# W5: every rule on the numbers 0 to 4, counting by five, against far steps of total one, with and without a far look
N = 5
RULES = list(itertools.product(range(N), repeat=N))
def left(weights, look):
    pages = list(itertools.product(range(N), repeat=len(weights)))
    return [f for f in RULES if (not look or f[0] == 0) and all(f[sum(w * p for w, p in zip(weights, q)) % N] == sum(w * f[p] for w, p in zip(weights, q)) % N for q in pages)]
counts = [(len(left(w, False)), len(left(w, True))) for w in ((1, 1, -1), (2, -1))]
check("W5 the far look takes the rest", counts == [(25, 5)] * 2, "of 3125 rules, 25 trade places with a far gap that ticks, weights 1, 1 and -1, or with a far clock that coasts, weights 2 and -1: straight lines, any rest. With a far look as well, 5: no rest")

out.append(f"{sum(results.values())}/{len(results)} pass")
print("\n".join(out))
json.dump(results, open(os.path.join(HERE, "results.json"), "w"), indent=1)
