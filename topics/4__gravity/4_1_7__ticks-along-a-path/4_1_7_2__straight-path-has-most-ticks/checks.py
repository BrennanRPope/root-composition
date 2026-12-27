"""4.1.7.2: the straight path has the most ticks. Everything here is exact: whole numbers and fractions."""
import json, os, random
from fractions import Fraction as F
from itertools import combinations
here = os.path.dirname(os.path.abspath(__file__)); results = {}


def check(name, ok, words):
    results[name] = bool(ok); __name__ == "__main__" and print(("PASS  " if ok else "FAIL  ") + name + ": " + words)


# light speed 1; a leg is (time, place, ...) and its own ticks, with time^2 - place^2 = ticks^2
def leg(ratio, ticks): return (ticks * (ratio + 1 / ratio) / 2, ticks * (ratio - 1 / ratio) / 2), ticks
def dot(a, b): return a[0] * b[0] - sum(x * y for x, y in zip(a[1:], b[1:]))
def area(a, b): return a[0] * b[1] - a[1] * b[0]
def end(path): return tuple(map(sum, zip(*(s for s, _ in path))))
def ticks(path): return sum(n for _, n in path)
def loss(a, b): return 2 * dot(a[0], b[0]) - 2 * a[1] * b[1]
def losses(path): return sum(loss(a, b) for a, b in combinations(path, 2))


BENT = [leg(F(3), 4), leg(F(3, 4), 4)]                      # the page's first picture
rng = random.Random(4172)
def ratio(): return F(rng.randint(1, 9), rng.randint(1, 9))
def in_three(ticks):
    """A leg with three directions of space: any small velocity in fractions, by the map from the ball."""
    while True:
        p = [F(rng.randint(-9, 9), 10) for _ in range(3)]; s = sum(x * x for x in p)
        if s < 1: return (ticks * (1 + s) / (1 - s), *(2 * ticks * x / (1 - s) for x in p)), ticks


paths = [[leg(ratio(), rng.randint(1, 5)) for _ in range(rng.randint(1, 9))] for _ in range(2000)]

# S1: the exact line
check("S1 the straight path's square is the ticks' square and the losses", all(dot(end(p), end(p)) == ticks(p) ** 2 + losses(p) for p in paths) and dot(end(BENT), end(BENT)) == 100 and ticks(BENT) == 8 and losses(BENT) == 36,
      f"{len(paths)} random paths of 1 to 9 legs; in the picture 100 = 64 + 36")

# S2: each two legs lose by the square of their area, and nothing only when they go one way
pairs = [(a, b) for p in paths for a, b in combinations(p, 2)]
check("S2 a loss goes by the square of the area", all(loss(a, b) * (loss(a, b) + 4 * a[1] * b[1]) == 4 * area(a[0], b[0]) ** 2 and (loss(a, b) > 0) == (area(a[0], b[0]) != 0) and loss(a, b) >= 0 for a, b in pairs), f"{len(pairs)} pairs of legs")

# S3: half the bend, a quarter of the loss, more and more nearly
def bend(e): return loss(leg(1 + e, 1), leg(1 / (1 + e), 1))
shares = [bend(F(1, 2 ** k)) / bend(F(1, 2 ** (k + 1))) for k in (1, 4, 8)]
check("S3 half the bend loses a quarter", abs(shares[-1] - 4) < F(1, 50) and shares[0] < shares[1] < shares[2] < 4, "the loss of a bend over that of half the bend: " + ", ".join(f"{float(s):.3f}" for s in shares) + " for smaller and smaller bends")

# S4: with a turn of (40 + 9i)/41 for each tick, the arrows of two paths to one end are as near as the limit says
turn = (F(40, 41), F(9, 41)); small = (turn[0] - 1) ** 2 + turn[1] ** 2
def arrow(n):
    a = (F(1), F(0))
    for _ in range(n): a = (a[0] * turn[0] - a[1] * turn[1], a[0] * turn[1] + a[1] * turn[0])
    return a
cases = [([leg(F(r), n), leg(F(1, 1) / r, n)], F(n) * (r + F(1, 1) / r) / 2 * 2) for r in (F(2), F(3), F(3, 2), F(4, 3), F(5, 4)) for n in (4, 12, 20, 40, 60)]
cases = [(p, int(R)) for p, R in cases if R.denominator == 1]
near = all(end(p) == (R, 0) and (2 * ticks(p)) ** 2 * ((arrow(R)[0] - arrow(ticks(p))[0]) ** 2 + (arrow(R)[1] - arrow(ticks(p))[1]) ** 2) <= losses(p) ** 2 * small for p, R in cases)
check("S4 arrows near the straight path agree", near and len(cases) > 5, f"{len(cases)} paths out and back, from {min(ticks(p) for p, _ in cases)} to {max(ticks(p) for p, _ in cases)} ticks")

# S5: with three directions of space the same line holds, and no path beats the straight one. This isn't in Lean
wide = [[in_three(rng.randint(1, 5)) for _ in range(rng.randint(2, 6))] for _ in range(1000)]
check("S5 three directions of space", all(dot(end(p), end(p)) == ticks(p) ** 2 + losses(p) and all(loss(a, b) >= 0 for a, b in combinations(p, 2)) for p in wide), f"{len(wide)} random paths")

if __name__ == "__main__":
    print(f"{sum(results.values())} of {len(results)} pass")
    json.dump(results, open(os.path.join(here, "results.json"), "w"), indent=1)
