"""3.3.3.4.26: what a pull never touches. Whole numbers and exact fractions."""
import json, os, random
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
random.seed(2)
out, results = [], {}


def check(name, ok, note):
    results[name] = bool(ok)
    out.append(f"{'PASS' if ok else 'MISS'}  {name}: {note}")


def pull(w, x): return [sum(w[j][i] * (x[i] - x[j]) for i in range(len(x))) for j in range(len(x))]


def links(n, low, high, chance=1.0):
    """Strengths, equal on both sides of every link."""
    w = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i): w[i][j] = w[j][i] = random.randint(low, high) if random.random() < chance else 0
    return w


def rank(rows):
    rows, r = [[F(x) for x in row] for row in rows], 0
    for c in range(len(rows[0])):
        p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if p is None: continue
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(r + 1, len(rows)):
            f = rows[i][c] / rows[r][c]; rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def clusters(w):
    left, count = set(range(len(w))), 0
    while left:
        walk = [left.pop()]; count += 1
        while walk:
            j = walk.pop(); near = {i for i in left if w[j][i]}; left -= near; walk += near
    return count


# W1: the total goes on as it went
ok = True
for _ in range(100):
    n = random.randint(2, 8); w = links(n, -3, 3); rest = [random.randint(-2, 2) for _ in range(n)]
    x, y = ([random.randint(-9, 9) for _ in range(n)] for _ in range(2)); start, step = sum(x), sum(y) - sum(x)
    for t in range(2, 12):
        p = pull(w, y); x, y = y, [2 * b - a + r + q for a, b, r, q in zip(x, y, rest, p)]
        ok &= sum(y) == start + t * step + sum(rest) * t * (t - 1) // 2
check("W1 only a rest moves the total", ok, "100 nets of two to eight clocks, any strengths equal on both sides, ten ticks each: the total goes on as it went and bends by the rests alone")

# W2: a pull that isn't returned
w = [[0, 1, 0], [0, 0, 0], [0, 0, 0]]
check("W2 a pull that isn't returned", sum(pull(w, [0, 3, 10])) == 3, "clock 0 is pulled by clock 1 and doesn't pull back: the pulls total 3, not nought")

# W3: what no pull touches, one for each cluster
ok = True
for _ in range(200):
    n = random.randint(2, 9); w = links(n, 1, 4, .3)
    ok &= n - rank([pull(w, [int(i == j) for i in range(n)]) for j in range(n)]) == clusters(w)
check("W3 one shared value for each cluster", ok, "200 random nets whose links pull together: the settings that no pull touches number exactly the clusters")

# W4: strands added up
def run(alike):
    cells, strands = random.randint(2, 5), random.randint(2, 4)
    w = links(cells, 0, 3); each = [w if alike else links(cells, 0, 3) for _ in range(strands)]; among = [links(strands, -2, 2) for _ in range(cells)]
    x, y = ([[random.randint(-9, 9) for _ in range(cells)] for _ in range(strands)] for _ in range(2))
    p = [pull(each[s], y[s]) for s in range(strands)]; q = [pull(among[j], [y[s][j] for s in range(strands)]) for j in range(cells)]
    z = [[2 * y[s][j] - x[s][j] + p[s][j] + q[j][s] for j in range(cells)] for s in range(strands)]
    X, Y, Z = ([sum(v[s][j] for s in range(strands)) for j in range(cells)] for v in (x, y, z))
    return Z == [2 * b - a + r for a, b, r in zip(X, Y, pull(w, Y))]
alike, apart = [run(True) for _ in range(200)], [run(False) for _ in range(200)]
check("W4 a total of strands is a clock", all(alike) and not all(apart), f"200 crowds that the cells pull alike: the totals tick as one clock every time, whatever the strands do to each other; with strengths drawn for each strand by itself, {200 - sum(apart)} of 200 don't tick by the first one's")

# W5: how often a strand is found is not a clock
def turn(A, S):
    n = len(A)
    return ([(A[j] + A[(j + 1) % n] + S[(j + 1) % n] - S[j]) / 2 for j in range(n)], [(S[j] + S[j - 1] + A[j] - A[j - 1]) / 2 for j in range(n)])
seen = {}
for n in (2, 3, 6):
    A, S, odds = [F(1)] + [F(0)] * (n - 1), [F(0)] * n, []
    for _ in range(3): odds.append([x * x + y * y for x, y in zip(A, S)]); A, S = turn(A, S)
    asked = [2 * odds[1][j] - odds[0][j] + F(1, 2) * (odds[1][j - 1] + odds[1][(j + 1) % n] - 2 * odds[1][j]) for j in range(n)]
    seen[n] = (odds[2] == asked, odds[2][0], asked[0])
check("W5 how often it is found isn't a clock", seen[2][0] and not seen[3][0] and not seen[6][0], f"strength one half, two ticks from one cell: on a ring of 3 the strand is found at its first cell in {seen[3][1]} of the runs, and the pull asks for {seen[3][2]}; the same on a ring of 6; on a ring of 2 the two agree")

out.append(f"{sum(results.values())}/{len(results)} pass")
print("\n".join(out))
json.dump(results, open(os.path.join(HERE, "results.json"), "w"), indent=1)
