"""3.3.3.4.27: what holds an arrow's length. Whole numbers and exact fractions."""
import itertools, json, os
from fractions import Fraction
import numpy as np
here = os.path.dirname(os.path.abspath(__file__)); results = {}


def check(name, ok, words):
    results[name] = bool(ok); print(("PASS  " if ok else "FAIL  ") + name + ": " + words)


# W1: the face
face = [(x, y) for x in range(-5, 6) for y in range(-5, 6) if x * x + y * y == 25]
quarters = [(5, 0), (0, 5), (-5, 0), (0, -5)]
check("W1 a face with twelve marks", len(face) == 12, f"{len(face)} whole-number arrows have length five")


# W2: every small table of shares for two hands, and a rest: one new arrow
def held(tables, rests, marks):
    """For every table (rows: the new arrow's two parts; columns: x and y of hand one, then of hand two) and rest: is the length the same whatever the hands show?"""
    pages = np.array([a + b for a in marks for b in marks]).T
    new = np.einsum("tij,jp->tip", tables, pages)[:, None] + rests[None, :, :, None]
    size = (new ** 2).sum(2)
    return (size == size[:, :, :1]).all(2)


tables = np.array(list(itertools.product((-1, 0, 1), repeat=8))).reshape(-1, 2, 4)
rests = np.array(list(itertools.product((-5, 0, 5), repeat=2)))
twelve = held(tables, rests, face)
one, two = np.abs(tables[:, :, :2]).sum((1, 2)) > 0, np.abs(tables[:, :, 2:]).sum((1, 2)) > 0
alone = one[:, None].astype(int) + two[:, None] + (np.abs(rests).sum(1) > 0)[None, :]
columns = np.concatenate([tables.transpose(0, 2, 1), np.zeros((len(tables), 1, 2), int)], 1)
right = np.ones(twelve.shape, bool)
for i in range(4):
    right &= (tables[:, 0, i, None] * rests[None, :, 0] + tables[:, 1, i, None] * rests[None, :, 1]) == 0
    for j in range(i): right &= ((tables[:, :, i] * tables[:, :, j]).sum(1) == 0)[:, None]
for i in (0, 2): right &= ((tables[:, :, i] ** 2).sum(1) == (tables[:, :, i + 1] ** 2).sum(1))[:, None]
check("W2 one hand at most", (alone[twelve] <= 1).all() and (twelve == right).all(), f"{twelve.size} small steps on two hands, each with a rest: {int(twelve.sum())} hold the length, each reads one hand or none, and they are just the ones whose columns stand at right angles")

# W3: four marks are too few
four = held(tables, rests, quarters); fooled = four & (alone > 1)
example = np.array([[1, 1, 0, 0], [0, 0, 1, 1]]); where = int(np.where((tables == example).all((1, 2)))[0][0])
check("W3 four marks are too few", fooled.any() and fooled[where, 4], f"with hands at the quarter turns only, {int(fooled.sum())} of them read more than one thing and still pass, such as (x + y, x' + y')")


# W4: clocks that pull on each other, drawn as arrows
def pulled(strength, neighbors, shown):
    before, now, *beside = shown
    return tuple(2 * now[k] - before[k] + sum(strength * (b[k] - now[k]) for b in beside[:neighbors]) for k in (0, 1))


strengths = [Fraction(p, 12) for p in range(-24, 25)]; any_held = []
pages = [((5, 0),) * 8, ((4, 3), (5, 0)) + ((5, 0),) * 6, ((5, 0), (5, 0), (0, 5)) + ((5, 0),) * 5, ((5, 0), (5, 0)) + ((0, 5), (0, -5)) * 3]
for n in (1, 2, 3, 6):
    for s in strengths:
        if len({sum(v * v for v in pulled(s, n, p)) for p in pages}) == 1: any_held.append((n, s))
check("W4 no straight pull holds a clock's hand", not any_held, f"{len(strengths)} strengths, with one, two, three and six neighbours: the length changes every time, with strength nought as well")

# W5: a strand's tick on a ring of eight, every cell's arrow of length five at first
k, m, N = 1, 1, 8


def tick(a, b):
    """The line's tick (3.3.3.4.19): parts along (a) and across (b), everything grown by m*m + k*k."""
    return ([k * k * a[j] + m * m * a[(j + 1) % N] + k * m * (b[(j + 1) % N] - b[j]) for j in range(N)], [k * k * b[j] + m * m * b[j - 1] + k * m * (a[j] - a[j - 1]) for j in range(N)])


start = [face[i] for i in (0, 3, 7, 10, 5, 2, 8, 11)]; a, b = [p[0] for p in start], [p[1] for p in start]; grown = 1; rows = []
for t in range(5):
    rows.append([Fraction(a[j] ** 2 + b[j] ** 2, grown) for j in range(N)]); a, b = tick(a, b); grown *= (m * m + k * k) ** 2
totals = {sum(r) for r in rows}
check("W5 the total is held and no cell is", totals == {Fraction(200)} and all(len({r[j] for r in rows}) > 1 for j in range(N)), f"ring of {N}, four ticks: the squares total 200 each time, while a cell runs from {float(min(map(min, rows))):.1f} to {float(max(map(max, rows))):.1f}")

# W6: every pull on a dial of six marks
D = 6; straight = {tuple((p0 + n * g) % D for g in range(D)) for p0 in range(D) for n in range(D)}
hidden = {q for q in itertools.product(range(D), repeat=D) if all((q[(2 * z - u) % D] - 2 * q[z] + q[u]) % D == 0 for u in range(D) for z in range(D))}
check("W6 on a dial a pull is whole marks for each mark", hidden == straight, f"{D ** D} pulls on a dial of {D} marks: {len(hidden)} hide their order from a far clock that coasts, and they are a rest and a whole share of the gap")

# W7: an illustration of `OwnZeroTick.three_dims_whole_no_pull` and `dims_floor_iff`: a gap that flips sign from cell to cell obeys g' = (2 - 4dn)g - g_before in d directions, which stays bounded only for |2 - 4dn| <= 2
grows = {d: [n for n in range(-3, 4) if abs(2 - 4 * d * n) <= 2] for d in (1, 2, 3)}
check("W7 whole pulls and directions of space", grows == {1: [0, 1], 2: [0], 3: [0]}, "a gap that alternates from cell to cell stays bounded for whole strengths 0 and 1 on a line, and only for 0 in two and three directions; for three, `three_dims_whole_no_pull` says so")

json.dump({"passes": sum(results.values()), "checks": results, "cells of W5, tick by tick": [[str(x) for x in r] for r in rows]}, open(os.path.join(here, "results.json"), "w"), indent=1)
print(f"{sum(results.values())} of {len(results)} pass"); raise SystemExit(0 if all(results.values()) else 1)
