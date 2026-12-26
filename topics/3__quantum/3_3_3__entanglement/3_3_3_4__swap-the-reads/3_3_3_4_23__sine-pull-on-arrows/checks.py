"""3.3.3.4.23: is the clock net's sine pull a straight pull on arrows? Exact in fractions where the rule allows it, else in floating point."""
import cmath, json, math, os, random
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
random.seed(3)
out, results = [], {}


def check(name, ok, note):
    results[name] = bool(ok)
    out.append(f"{'PASS' if ok else 'MISS'}  {name}: {note}")


class A(tuple):
    """An arrow with parts in fractions."""
    def __new__(cls, x, y=0): return super().__new__(cls, (F(x), F(y)))
    def __add__(a, b): return A(a[0] + b[0], a[1] + b[1])
    def __sub__(a, b): return A(a[0] - b[0], a[1] - b[1])
    def __mul__(a, b): return A(a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
    def conj(a): return A(a[0], -a[1])
    def size(a): return a[0] ** 2 + a[1] ** 2


def total(arrows): return sum(arrows, A(0)) if arrows else A(0)
def straight(n, b, u, *near): return A(2 - n * len(near)) * u - b + A(n) * total(list(near))
def clock(): p, q = random.randrange(-6, 7), random.randrange(1, 7); return A(F(q * q - p * p, p * p + q * q), F(2 * p * q, p * p + q * q))
def anything(): return A(F(random.randrange(-9, 10), random.randrange(1, 5)), F(random.randrange(-9, 10), random.randrange(1, 5)))
def table(size, entry): return [[entry() for _ in range(size)] for _ in range(size)]
def both(rule, t): return rule(*[rule(*row) for row in t]), rule(*[rule(*col) for col in zip(*t)])
def hides(rule, tables): return all(x == y for x, y in (both(rule, t) for t in tables))


ok = True
for _ in range(200):
    b, u, *near = [anything() for _ in range(random.randrange(3, 9))]
    n, push = F(random.randrange(-6, 7), 4), F(random.randrange(-9, 10), 3)
    after = straight(n, b, u, *near) + A(push) * u
    ok &= (u.conj() * after)[1] == (b.conj() * u)[1] + n * sum((u.conj() * w)[1] for w in near)
check("K1 sideways part", ok, "200 draws with 1 to 6 neighbours, any lengths, any push along the arrow: the turning changes by exactly the strength times the sideways parts")

ring = [clock() for _ in range(12)]
turn = lambda row: [A(2 - 2 * F(1, 2)) * row[i] + A(F(1, 2)) * (row[i - 1] + row[(i + 1) % 12]) for i in range(12)]
def kept(x, y): return sum(a.size() + b.size() - (a.conj() * c)[0] for a, b, c in zip(y, x, turn(x)))
x, y = ring, [straight(F(1, 2), ring[i], ring[i], ring[i - 1], ring[(i + 1) % 12]) for i in range(12)]
start, spread = kept(x, y), []
for _ in range(20):
    x, y = y, [straight(F(1, 2), x[i], y[i], y[i - 1], y[(i + 1) % 12]) for i in range(12)]
    spread += [float(a.size()) ** .5 for a in y]
check("L1 lengths drift", kept(x, y) == start and max(spread) > 1.5 and min(spread) < .5, f"a ring of 12 arrows of length one, strength one half, 20 straight ticks: lengths run from {min(spread):.2f} to {max(spread):.2f}, while the ring's one kept total stays the same to the last digit")
check("M0 straight tick", all(hides(lambda *w: straight(n, *w), [table(k + 2, clock) for _ in range(20)]) for n in (F(1, 7), F(1), F(3)) for k in (2, 6)), "with 2 and 6 neighbours, at three strengths: the order never shows on 120 tables of clocks")


def mirrored(n, b, u, *near):
    """Hold the length by mirroring the value before through the direction of (value before + straight next)."""
    h = straight(n, A(0), u, *near); return A(1 / h.size()) * h * h * b.conj()
def tries(rule, tables):
    seen = []
    for t in tables:
        try: seen.append(both(rule, t))
        except ZeroDivisionError: pass
    return seen
strengths = [F(k, 12) for k in range(-6, 31)]
hidden = {k: [str(n) for n in strengths if all(x == y for x, y in tries(lambda *w: mirrored(n, *w), [table(k + 2, clock) for _ in range(6)]))] for k in (2, 3, 6)}
check("M1 mirrored length", hidden == {2: ["0", "1"], 3: ["0"], 6: ["0"]}, f"37 strengths from minus a half to two and a half: with 2 neighbours the order is hidden only at strengths {' and '.join(hidden[2])}, with 3 or 6 only at 0")
check("M2 strength one", all(mirrored(F(1), b, u, l, r) == l * r * b.conj() for b, u, l, r in ([clock() for _ in range(4)] for _ in range(200)) if (l + r).size()), "with 2 neighbours at strength one the mirrored next value is left times right with before undone, on 200 draws")
bend = lambda m, n, z: ((A(m) + A(n) * z * z) * ((A(m) + A(n) * z).conj() * (A(m) + A(n) * z).conj()))[1]
check("M3 the bend", all(bend(m, n, z) == 2 * m * n * (n - m) * z[1] * (1 - z[0]) for m, n, z in ((F(random.randrange(-9, 10), 4), F(random.randrange(-9, 10), 4), clock()) for _ in range(300))), "on the middle-gap table with gap g to the neighbours that moved, held by the mirror, the piece that shows the order is 2mn(n - m) sin g (1 - cos g), exactly, where m weighs the clock and the level neighbours together and n the ones that moved")

# The pages' own rule steps the angle: twice now, less before, plus h squared times the sum of the sines. As an arrow it is a held tick.
def pages(k, b, u, *near): return cmath.exp(1j * (2 * cmath.phase(u) - cmath.phase(b) + k * sum(math.sin(cmath.phase(w / u)) for w in near)))
def pushed(k, b, u, *near):
    """Hold the length by a push along the arrow: the sine of the next turn is the sine of the last one plus the pull."""
    s = (u / b).imag + k * sum((w / u).imag for w in near); return u * complex(math.sqrt(1 - s * s), s)
def rescaled(k, b, u, *near):
    z = (2 - k * len(near)) * u - b + k * sum(near); return z / abs(z)
def mirror(k, b, u, *near):
    h = (2 - k * len(near)) * u + k * sum(near); return h * h / abs(h) ** 2 / b
def angles(size, reach): return [[cmath.exp(1j * random.uniform(-reach, reach)) for _ in range(size)] for _ in range(size)]
def worst(rule, size, reach, runs=60): return max(abs(x - y) for x, y in (both(rule, angles(size, reach)) for _ in range(runs)))
rows = {(k, n): worst(lambda *w: pages(k, *w), n + 2, math.pi) for k in (.0025, .1, 1) for n in (2, 6)}
wide = {name: worst(lambda *w: rule(.3, *w), 4, .15) for name, rule in (("push along the arrow", pushed), ("divide by the length", rescaled), ("mirror", mirror))}
check("M4 the pages' rule", min(rows.values()) > 1e-4 and min(wide.values()) > 1e-6, f"the pages' sine rule shows the order at every strength and number of neighbours tried (60 tables each, in floating point; from {min(rows.values()):.1e} at the smallest step to {max(rows.values()):.1f}); so do three ways to put the length back at strength 0.3 (" + ", ".join(wide) + ")")
drawn = [[[random.uniform(-.2, .2) for _ in range(4)] for _ in range(4)] for _ in range(400)]
half = [max(abs(x - y) for x, y in (both(lambda *w: pages(.3, *w), [[cmath.exp(1j * r * v) for v in row] for row in t]) for t in drawn)) for r in (1, .5)]
def tied(rule, moved, still, gap):
    """At rest; each moved neighbour is tied to a far clock that goes from no turn to the gap."""
    z = cmath.exp(1j * gap); return both(rule, [[1] * (2 + moved + still)] * 2 + [[1] + [z] * (1 + moved + still)] * moved + [[1] * (2 + moved + still)] * still)
def shown(n, moved, still): x, y = tied(lambda *w: pushed(n, *w), moved, still, .2 / max(1, abs(n * moved))); return abs(x - y) > 1e-9
kept_hidden = {k: [str(n) for n in strengths if not any(shown(float(n), m, k - m) for m in range(1, k + 1))] for k in (1, 2, 3, 6)}
alone = worst(lambda *w: pushed(1, *w), 3, .1)
check("M6 pushed length", kept_hidden == {1: ["0", "1"], 2: ["0"], 3: ["0"], 6: ["0"]} and alone > 1e-6, f"the push along the arrow at the same 37 strengths, on the table of the proof with a gap small enough for the push: only strength 0 passes with 2, 3 or 6 neighbours; one neighbour alone passes at 1 too, and then shows the order on other tables (by {alone:.1e})")
check("M5 small gaps", 7.5 < half[0] / half[1] < 8.5, f"the same 400 tables with every gap halved: what shows of the order falls {half[0] / half[1]:.1f}-fold, as the cube of the gap: for small gaps the sine is straight")


def drift(rule, h):
    x = [.3 * math.sin(2 * math.pi * i / 16) + .8 * math.cos(6 * math.pi * i / 16) for i in range(16)]
    a = b = [cmath.exp(1j * v) for v in x]; p = q = a
    for _ in range(round(3 / h)):
        a, b = b, [rule(h * h, a[i], b[i], b[i - 1], b[(i + 1) % 16]) for i in range(16)]
        p, q = q, [pages(h * h, p[i], q[i], q[i - 1], q[(i + 1) % 16]) for i in range(16)]
    return max(abs(s - t) for s, t in zip(b, q))
def rates(h, ticks):
    """The step as 4.4.29.33 and 4.4.29.35 write it, with rates: half a push, a move, half a push."""
    th, w = [.3 * math.sin(2 * math.pi * i / 16) + .8 * math.cos(6 * math.pi * i / 16) for i in range(16)], [.1 * i for i in range(16)]
    force = lambda th: [math.sin(th[i - 1] - th[i]) + math.sin(th[(i + 1) % 16] - th[i]) for i in range(16)]
    seen, f = [th], force(th)
    for _ in range(ticks):
        w = [a + .5 * h * b for a, b in zip(w, f)]; th = [a + h * b for a, b in zip(th, w)]; f = force(th); w = [a + .5 * h * b for a, b in zip(w, f)]; seen.append(th)
    return [[cmath.exp(1j * v) for v in row] for row in seen]
seen = rates(.05, 60)
check("N0 same rule", max(abs(pages(.05 ** 2, a[i], b[i], b[i - 1], b[(i + 1) % 16]) - c[i]) for a, b, c in zip(seen, seen[1:], seen[2:]) for i in range(16)) < 1e-12, "the step as the clock net's pages write it, with rates, is this file's sine rule, to rounding over 60 ticks")
falls = {name: drift(rule, .1) / drift(rule, .05) for name, rule in (("push", pushed), ("mirror", mirror))}
check("N1 small steps", all(3.5 < v < 4.5 for v in falls.values()), "a row of 16 clocks for 3 time units: the straight tick with its length put back closes in on the pages' rule fourfold when the step is halved (" + ", ".join(f"{k} {v:.2f}" for k, v in falls.items()) + ")")

size = 9
count = [[(i - 4) * (i == j) for j in range(size)] for i in range(size)]
hop = [[int(abs(i - j) == 1) for j in range(size)] for i in range(size)]
times = lambda x, y: [[sum(x[i][k] * y[k][j] for k in range(size)) for j in range(size)] for i in range(size)]
gap = [[p - q for p, q in zip(r, s)] for r, s in zip(times(count, hop), times(hop, count))]
check("O1 one whole count", all(gap[i][j] == (i - j) * hop[i][j] for i in range(size) for j in range(size)), "written on arrows with one entry for each whole count, the cost cos moves one count over, a straight step; what it does to the count is up less down, twice i times the sine, exactly")

out.append(f"{sum(results.values())}/{len(results)} pass")
print("\n".join(out))
if __name__ == "__main__":
    json.dump(results, open(os.path.join(HERE, "results.json"), "w"), indent=1)
