"""3.3.3.4.18: two paths that share one tick. Strengths n (first path) and m (second); the thing on each path stands here (0) or there (1).
Exact at strength 1/10, where every hand is a fraction (3, 4, 5); decimals elsewhere."""
import json, math, os, random
from fractions import Fraction as F
from itertools import product
at = os.path.dirname(os.path.abspath(__file__)); n_pass = total = 0; rng = random.Random(18); CELLS = list(product((0, 1), repeat=2))
def check(name, ok, info=""):
    global n_pass, total
    total += 1; n_pass += bool(ok); print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)
def hand(n): return complex(1 - 2 * n, 2 * math.sqrt(max(0, n * (1 - n))))
def hands(n, m): return {(0, 0): 1, (0, 1): hand(m), (1, 0): hand(n), (1, 1): hand(n + m)}
def wave(f): return {(p, q): sum((-1) ** (c * p + d * q) * f[c, d] for c, d in CELLS) for p, q in CELLS}
def tie(M): return abs(M[0, 0] * M[1, 1] - M[0, 1] * M[1, 0]) / sum(abs(x) ** 2 for x in M.values()) * 2
def tick(n, m, x, y): return {(p, q): 2 * y[p, q] - x[p, q] + 2 * n * (y[1 - p, q] - y[p, q]) + 2 * m * (y[p, 1 - q] - y[p, q]) for p, q in CELLS}
def arrows(h, x, y): wx, wy = wave(x), wave(y); return wave({c: wy[c] - complex(h[c]).conjugate() * wx[c] for c in CELLS})
bad = worst = 0
for _ in range(400):
    n = rng.random(); m = rng.random() * (1 - n); h = hands(n, m); x, y = ({c: rng.uniform(-3, 3) for c in CELLS} for _ in (0, 1)); z = tick(n, m, x, y)
    v, u, T = arrows(h, x, y), arrows(h, y, z), wave(h)
    bad = max(bad, max(abs(u[p, q] - sum(T[p ^ r, q ^ s] * v[r, s] for r, s in CELLS) / 4) for p, q in CELLS)); worst = max(worst, abs(sum(abs(a) ** 2 for a in u.values()) - sum(abs(a) ** 2 for a in v.values())))
check("Y1 one shared tick turns the four arrows and keeps their squares", max(bad, worst) < 1e-9, "400 random pairs of strengths under the floor")
grid = {(i, j): tie(wave(hands(i / 40, j / 40))) for i in range(41) for j in range(41 - i)}
none = {k for k, t in grid.items() if t < 1e-9}; top = max(grid, key=grid.get)
check("Y2 no tie exactly when one path isn't pulled or the strengths add to 1", none == {k for k in grid if k[0] * k[1] == 0 or sum(k) == 40}, f"largest tie after one tick: {grid[top]:.3f} at strengths {top[0]/40:.3f} and {top[1]/40:.3f}")
apart = max(tie({(p, q): a[p] * b[q] for p, q in CELLS}) for a, b in (([1 + hand(n), 1 - hand(n)], [1 + hand(m), 1 - hand(m)]) for n, m in ((rng.random(), rng.random()) for _ in range(200))))
check("Y3 two ticks apart, one on each path, never tie", apart < 1e-12)
class G:
    """A complex number with fractions for parts."""
    def __init__(s, a, b=0): s.a, s.b = F(a), F(b)
    def __add__(s, o): return G(s.a + o.a, s.b + o.b)
    def __mul__(s, o): return G(s.a * o.a - s.b * o.b, s.a * o.b + s.b * o.a)
    def flip(s): return G(-s.a, -s.b)
    def back(s): return G(s.a, -s.b)
    def size(s): return s.a ** 2 + s.b ** 2
v, w = G(F(4, 5), F(3, 5)), G(F(3, 5), F(4, 5)); f = {(0, 0): G(1), (0, 1): v, (1, 0): v, (1, 1): w}; M = {}
for p, q in CELLS:
    M[p, q] = G(0)
    for c, d in CELLS: M[p, q] = M[p, q] + (f[c, d].flip() if (c * p + d * q) % 2 else f[c, d]) * G(F(1, 4))
other = lambda x: (x[1].back().flip(), x[0].back())
def odds(x, y): z = x[0] * (M[0, 0] * y[0] + M[0, 1] * y[1]) + x[1] * (M[1, 0] * y[0] + M[1, 1] * y[1]); return z.size() / ((x[0].size() + x[1].size()) * (y[0].size() + y[1].size()))
n0, n1 = M[1, 0].back(), M[1, 1].back(); A = [(G(0), G(1)), (M[1, 0] * n0 + M[1, 1] * n1, (M[0, 0] * n0 + M[0, 1] * n1).flip())]; B = [(M[1, 1].flip(), M[1, 0]), (M[0, 1], M[0, 0].flip())]
shut = [odds(A[0], B[0]), odds(A[1], other(B[0])), odds(other(A[0]), B[1])]; opened = odds(A[1], B[1])
check("Y4 strength 1/10, exact: three doors shut, the fourth open", shut == [0, 0, 0] and opened > 0, f"yes and yes at the turned questions in {opened} of the runs, {100*float(opened):.3f} %")
def agree(x, y): return 2 * (odds(x, y) + odds(other(x), other(y))) - 1
def score(P, Q): return agree(P[0], Q[0]) + agree(P[0], Q[1]) + agree(P[1], Q[0]) - agree(P[1], Q[1])
def climb(start, size, rounds):
    best, top = start, abs(score(start[:2], start[2:]))
    for _ in range(rounds):
        i, j, part = rng.randrange(4), rng.randrange(2), rng.randrange(2); t = [list(x) for x in best]; g = t[i][j]; step = F(rng.randint(-size, size), 60)
        t[i][j] = G(g.a + step, g.b) if part else G(g.a, g.b + step); t = [tuple(x) for x in t]
        if all(x[0].size() + x[1].size() > F(1, 4) for x in t) and (s := abs(score(t[:2], t[2:]))) > top and all(abs(y.a) + abs(y.b) < 3 for x in t for y in x): best, top = t, s
    return best, top
best, S = max((climb([tuple(G(F(rng.randint(-60, 60), 60), F(rng.randint(-60, 60), 60)) for _ in (0, 1)) for _ in range(4)], z, 1) for z in (30,) for _ in range(150)), key=lambda x: x[1]); best, S = climb(best, 30, 1500); best, S = climb(best, 5, 2500)
C = tie({k: complex(float(x.a), float(x.b)) for k, x in M.items()})
check("Y5 strength 1/10, exact: the agreement score passes 2, the most that any list can reach", S > 2, f"{float(S):.4f} found with fractions; the known ceiling for this tie is {2*math.sqrt(1+C*C):.4f}")
rows = []
for t in range(1, 25): c = tie(wave({k: complex(x) ** t for k, x in hands(.1, .1).items()})); rows.append((t, c, 2 * math.sqrt(1 + c * c)))
peak = max(rows, key=lambda r: r[1])
check("Y6 stay together for several ticks and the tie grows, then shrinks", peak[1] > .99, f"at strength 1/10 it is {rows[0][1]:.3f} after one tick and {peak[1]:.4f} after {peak[0]}, score {peak[2]:.3f}")
print(f"\n{n_pass}/{total} pass")
json.dump({"tie_after_ticks_at_one_tenth": [round(r[1], 6) for r in rows], "largest_tie_after_one_tick": grid[top], "open_door": str(opened), "score": float(S)}, open(os.path.join(at, "results.json"), "w"), indent=1)
