"""3.3.3.4.8: the split is a true turn; square counts meet the givens; every other power shows; each given is needed."""
import json, os, random
from itertools import product
from math import lcm
from places import *
random.seed(8); at = os.path.dirname(os.path.abspath(__file__)); n_pass = total = 0
def check(name, ok, info=""):
    global n_pass, total
    total += 1; n_pass += bool(ok); print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)
ARROWS = [(1, 2), (2, -1), (2, 2), (1, 1, 2), (-1, 2, 1)]; square = lambda a: a * a
good = True
for x in ARROWS:
    L, F = split_turn(x); good &= is_turn(F, L * L) and turn_far(whole(x), F) == {k: L for k in split(x)}
check("S1 one formula for the split: a true turn of the far places that takes every arrow x to x² unit arrows", good, f"{len(ARROWS)} sets of arrows, signs included")
def laws(x, home, cells, runs):
    """The counts of (here, E, C) at each setting. Home: no turn, the split. Away: an exchange at E or not, its undoing or not."""
    W, S = whole(x), split(x); C = [p for p in places(x) if p[1] is not None]; H = {"rest": home(W, runs), "split": cells(S, runs)}; A = {}
    for i, j in product(C, C):
        X = at_E(S, i, j); assert undo(X, i, j) == S
        A[i, j] = {(0, 0): cells(S, runs), (1, 0): {(s, trade(e, i, j), c): n for (s, e, c), n in cells(S, runs).items()}, (0, 1): undo(cells(S, runs), i, j), (1, 1): cells(undo(X, i, j), runs)}
    return H, A
def givens(x, H, A):
    order = end(H["rest"], 0) == end(H["split"], 0) and all(end(a[g, 0], 1) == end(a[g, 1], 1) and end(a[0, f], 0, 2) == end(a[1, f], 0, 2) for a in A.values() for g in (0, 1) for f in (0, 1))
    table = all(a[0, 0] == H["split"] == a[1, 1] for a in A.values())
    zero = all(set(a[0, 0]) <= set(split(x)) for a in A.values())
    return order, table, zero
met = squares = True
for x in ARROWS:
    N = sum(a * a for a in x); H, A = laws(x, lambda T, r: share(T, square, r), lambda T, r: share(T, square, r), N)
    met &= all(givens(x, H, A)); squares &= all(end(H[f], 0) == {(s,): a * a for s, a in enumerate(x)} for f in H)
check("S2 the square counts, one run for each cell, meet all three givens", met)
check("S3 and the counts here are the squares", squares)
powers = {"even over whatever is live": 0, "lengths": 1, "squares": 2, "cubes": 3, "fourth powers": 4}; x = (1, 2); runs = lcm(5, *(1 + 2 ** p for p in powers.values())); said = {}
for name, p in powers.items():
    H, A = laws(x, lambda T, r: share(T, lambda a: abs(a) ** p, r), lambda T, r: share(T, square, r), runs); said[name] = givens(x, H, A)
check("S4 arrows 1 and 2: of five powers only the square keeps the order hidden; all five pass the other givens", all(g[1:] == (True, True) and g[0] == (n == "squares") for n, g in said.items()))
noise = lambda T, r: {(s, (t, k), (t, k)): r // 10 for s in range(2) for (t, k) in places(x) if k is not None}
even = lambda T, r: {k: r // 2 for k in T}; unit = lambda T, r: share(T, square, r)
def even_split(T, r): return {k: r // (2 * x[k[0]] ** 2) for k in T}
A_ = laws(x, unit, unit, 40)[1]; H_ = {"rest": even(whole(x), 40), "split": even_split(split(x), 40)}
drop = [said["cubes"], givens(x, H_, A_)]
Hn = {"rest": even(whole(x), 40), "split": noise(None, 40)}; drop.append(givens(x, Hn, {ij: {gf: noise(None, 40) for gf in product((0, 1), (0, 1))} for ij in A_}))
check("S5 each given is needed: without it, other odds than one to four pass the other two", drop == [tuple(i != j for i in range(3)) for j in range(3)])
moved = {2: 0, 4: 0}; tries = 0
while tries < 300:
    M = [[random.randint(-5, 5) for _ in range(4)] for _ in range(3)]; v = [random.randint(-3, 3) for _ in range(4)]; q = sum(a * a for a in v)
    if not q or not any(map(any, M)): continue
    tries += 1; K = [[sum(r[i] * ((q if i == j else 0) - 2 * v[i] * v[j]) for i in range(4)) for j in range(4)] for r in M]
    for p in moved:
        a, b = [sum(t ** p for t in r) for r in M], [sum(t ** p for t in r) for r in K]; moved[p] += any(m * sum(b) != n * sum(a) for m, n in zip(a, b))
check("S6 the other way round: squares never show, on 300 random tables and far turns; fourth powers do", moved[2] == 0 < moved[4], f"in {moved[4]}")
print(f"\n{n_pass}/{total} pass")
json.dump({"arrows": ARROWS, "fourth_powers_show": moved[4]}, open(os.path.join(at, "results.json"), "w"), indent=1)
raise SystemExit(n_pass != total)
