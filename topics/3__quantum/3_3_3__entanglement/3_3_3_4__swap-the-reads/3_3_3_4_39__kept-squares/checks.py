"""3.3.3.4.39, by numbers: which updates keep the squares, which hide their order, what squares that weigh the clocks keep, and what a kept total can't do. Whole numbers and fractions only."""
import json, os, random
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
rng = random.Random(20261228)
out, results = [], {}
def check(name, ok, note):
    results[name] = bool(ok); out.append(f"{'PASS' if ok else 'FAIL'}  {name}: {note}")

some = lambda n, top=9: [rng.randint(-top, top) for _ in range(n)]
def total(s, rest, now, before):
    n = len(now)
    return (2 * sum((a - b) ** 2 for a, b in zip(now, before)) + sum(s[j][i] * (now[i] - now[j]) * (before[i] - before[j]) for j in range(n) for i in range(n))
            - 2 * sum(r * (a + b) for r, a, b in zip(rest, now, before)))
def go(push, rest, before, now):
    n = len(now)
    return [2 * now[j] - before[j] + rest[j] + sum(push(j, i, now[i] - now[j]) for i in range(n) if i != j) for j in range(n)]
def net(n):
    s = [[0] * n for _ in range(n)]
    for j in range(n):
        for i in range(j): s[i][j] = s[j][i] = F(rng.randint(-6, 6), rng.randint(1, 3))
    return s
def keeps(s, rest_in_total, push, rest, n):
    for _ in range(8):
        b, x = some(n), some(n)
        if total(s, rest_in_total, go(push, rest, b, x), x) != total(s, rest_in_total, x, b): return False
    return True

# K1. How the total moves, for next values that follow no rule.
bad = 0
for _ in range(1500):
    n = rng.randint(1, 6); s, r, b, x, y = net(n), some(n), some(n), some(n), some(n)
    tick = go(lambda j, i, g: s[j][i] * g, r, b, x)
    bad += total(s, r, y, x) - total(s, r, x, b) != 2 * sum((c - a) * (c - t) for a, c, t in zip(b, y, tick))
check("K1 how the total moves", bad == 0, "1500 random nets of one to six clocks, next values drawn at random")

# K2. Which pulls keep the squares.
n_try, tally = 200, {}
for kind in ("straight and returned", "one link pulls its ends unequally", "one lone rest", "bent and returned", "steady and returned"):
    k = 0
    for _ in range(n_try):
        n = rng.randint(2, 6); s = net(n); s[0][1] = s[1][0] = F(1, 2); r = [0] * n
        more = F(rng.randint(1, 4), 3)
        push = {"straight and returned": lambda j, i, g: s[j][i] * g,
                "one link pulls its ends unequally": lambda j, i, g: (s[j][i] + (more if (j, i) == (0, 1) else 0)) * g,
                "one lone rest": lambda j, i, g: s[j][i] * g,
                "bent and returned": lambda j, i, g: s[j][i] * g + (more * g ** 3 if {j, i} == {0, 1} else 0),
                "steady and returned": lambda j, i, g: s[j][i] * g + (more if (j, i) == (0, 1) else -more if (j, i) == (1, 0) else 0)}[kind]
        if kind == "one lone rest": r[0] = rng.choice([-2, -1, 1, 2])
        k += keeps(s, [0] * n, push, r, n)
    tally[kind] = k
check("K2 which pulls keep the squares", tally["straight and returned"] == n_try and sum(tally.values()) == n_try, "; ".join(f"{a} {b} of {n_try}" for a, b in tally.items()))

# K3. Which hide the order: one clock with three neighbors, on random shared tables of what is read here and there.
def shows(push, rest):
    f = lambda w: 2 * w[1] - w[0] + rest + sum(push(i, w[i + 2] - w[1]) for i in range(3))   # before, now, three neighbors
    k = 0
    for _ in range(300):
        T = [some(5, 5) for _ in range(5)]
        k += f([f([T[a][b] for b in range(5)]) for a in range(5)]) != f([f([T[a][b] for a in range(5)]) for b in range(5)])
    return k
sh = {"straight, unequal, with a rest": shows(lambda i, g: (2, -3, 5)[i] * g, 4), "straight": shows(lambda i, g: g, 0), "cubes": shows(lambda i, g: g ** 3, 0)}
check("K3 which hide the order", list(sh.values())[:2] == [0, 0] and sh["cubes"] > 290, "; ".join(f"{a}: shown on {b} of 300 tables" for a, b in sh.items()))

# R1, R2. A rest: the total with its extra term is kept, and has no least value.
ok = all(keeps(s, r, lambda j, i, g: s[j][i] * g, r, 4) for s, r in ((net(4), some(4)) for _ in range(200)))
check("R1 with a rest", ok, "200 nets of four clocks, each with a rest: the total less rest x (now + before) is kept")
low = [total([[0, F(1, 4)], [F(1, 4), 0]], [1, 0], [x, x], [x, x]) for x in (1, 10, 100, 1000)]
check("R2 and no floor", low == [-4, -40, -400, -4000], f"two clocks at rest together, one of them with a rest of one: total {', '.join(map(str, low))} at 1, 10, 100, 1000")

# W1. Squares that weigh the clocks: mass times strength equal at both ends.
def weighed(m, s, now, before):
    return total([[m[j] * k for k in row] for j, row in enumerate(s)], [0] * len(m), now, before) + 2 * sum((w - 1) * (a - b) ** 2 for w, a, b in zip(m, now, before))
def tries(m, s):
    n = len(m); b, x = some(n), some(n); y = go(lambda j, i, g: s[j][i] * g, [0] * n, b, x)
    return weighed(m, s, y, x) == weighed(m, s, x, b), total(s, [0] * n, y, x) == total(s, [0] * n, x, b)
two = [tries([1, 2], [[0, 2], [1, 0]]) for _ in range(500)]
nets = []
for _ in range(500):
    n = rng.randint(2, 6); m = [rng.randint(1, 5) for _ in range(n)]; e = net(n)
    nets.append(tries(m, [[F(e[j][i]) / m[j] for i in range(n)] for j in range(n)])[0])
check("W1 squares that weigh the clocks", all(a for a, _ in two) and sum(b for _, b in two) < 100 and all(nets), f"two clocks of masses 1 and 2, pulled with strengths 2 and 1: the weighed total is kept from {sum(a for a, _ in two)} of 500 starts, the plain one from {sum(b for _, b in two)}; and from {sum(nets)} of 500 on random nets with mass times strength equal at both ends")

# G1. A ring of three, each pulled by the next one only.
b = x = [1, 0, 0]; size = []
for t in range(40): b, x = x, go(lambda j, i, g: g if i == (j + 1) % 3 else 0, [0] * 3, b, x); size.append(max(x) - min(x))
check("G1 straight and unequal can run away", size[9] < size[19] < size[29] < size[39] and size[39] > 10 ** 7, f"three clocks in a ring: farthest apart {size[9]}, {size[19]}, {size[29]} after 10, 20, 30 ticks")

# S1, S2. Bent pulls that keep something.
def nine(h, g):
    for _ in range(9): h, g = g, abs(g) - h
    return h, g
home = all(nine(h, g) == (h, g) for h in range(-30, 31) for g in range(-30, 31))
pull = [abs(g) - 2 * g for g in range(-2, 3)]
check("S1 a bent pull that comes home", home and len({b - a for a, b in zip(pull, pull[1:])}) > 1, f"next = |now| - before: all 3721 starts are back after nine ticks; the pull at gaps -2 to 2 is {pull}")
bad = 0; bent = 0
for _ in range(500):
    n, e = F(rng.randint(1, 3), 4), F(rng.randint(1, 3), 5); x, y, bx, by = [F(rng.randint(-9, 9), rng.randint(1, 3)) for _ in range(4)]; g = x - y
    p = (1 - n) * g / (1 + 2 * e * g * g) - g
    X, Y = 2 * x - bx + p, 2 * y - by - p
    K = lambda a, b, c, d: (a - c) ** 2 + (b - d) ** 2 + n * (a - b) * (c - d) + e * ((a - b) * (c - d)) ** 2
    bad += K(X, Y, x, y) != K(x, y, bx, by); bent += p != -n * g
check("S2 a bent pull that keeps a bent total", bad == 0 and bent > 400, f"500 starts of two clocks: the squares and a small extra term are kept, by a pull that isn't straight at {bent} of them")

out.append(f"{sum(results.values())}/{len(results)} pass")
if __name__ == "__main__":
    print("\n".join(out)); json.dump(results, open(os.path.join(HERE, "results.json"), "w"), indent=1)
    raise SystemExit(not all(results.values()))
