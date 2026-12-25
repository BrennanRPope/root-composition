"""3.3.3.4.7: quantum theory's own logs meet the three givens and come out even; each given is needed; a lopsided tie can't be undone."""
import json, os
from itertools import combinations, product
from math import lcm
from tables import TIES, times, flip, still, exchange, undo, counts, log, tally, here

at = os.path.dirname(os.path.abspath(__file__)); n_pass = total = 0
def check(name, ok, info=""):
    global n_pass, total
    total += 1; n_pass += bool(ok); print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)

turned = met = even = moved = cases = 0
for t in TIES:
    n = len(t); q = sum(x * x for x in t[0])
    for i, j in combinations(range(n), 2):
        f = undo(t, i, j); cases += 1; s = sum(x * x for x in f[0])
        turned += times(f, flip(f)) == still(n, s) == times(flip(f), f) and times(exchange(t, i, j), flip(f)) == [[q * x for x in r] for r in t]
        tables = {(a, b): times(g, flip(h)) for a, g in enumerate((t, exchange(t, i, j))) for b, h in enumerate((still(n), f))}
        runs = n * lcm(*(sum(counts(T)[0]) for T in tables.values()))
        L = {k: (log(T, runs, True), log(T, runs, False)) for k, T in tables.items()}
        J = {k: tally(v[0]) for k, v in L.items()}; name = list(range(n)); name[i], name[j] = j, i
        met += all(tally(v[0]) == tally(v[1]) for v in L.values()) and J[1, 1] == J[0, 0] and all(here(J[1, b], n) == [here(J[0, b], n)[name[k]] for k in range(n)] for b in (0, 1))
        even += all(here(T, n) == [runs // n] * n for T in J.values())
        moved += any(L[0, 0][1][u][0] != L[0, 1][1][u][0] for u in range(runs))
check("H1 the far turn that undoes an exchange of two answers is a true turn, and gives the table back", turned == cases, f"{len(TIES)} ties with 2, 3 or 4 answers, {cases} exchanges")
check("H2 one fixed list of runs with quantum theory's counts meets all three givens", met == cases)
check("H3 and every answer here has the same count, at all settings", even == cases)
check("H4 while single answers here, written second, do follow the far setting", moved > 0, f"in {moved} of {cases}")
def givens(c): return all(c[a, 0] == c[a, 1] for a in (0, 1)), c[1, 1] == c[0, 0], c[1, 0] == c[0, 0][::-1] and c[1, 1] == c[0, 1][::-1]
A, B = (3, 1), (1, 3)
drop = [givens({(0, 0): A, (0, 1): B, (1, 0): B, (1, 1): A}), givens({(0, 0): A, (0, 1): A, (1, 0): B, (1, 1): B}), givens({(0, 0): A, (0, 1): A, (1, 0): A, (1, 1): A})]
check("H5 each given is needed: without it, three against one passes the other two", drop == [(False, True, True), (True, False, True), (True, True, False)])
R = range(-8, 9); lop = [[1, 0], [0, 2]]; swapped = exchange(lop, 0, 1); found = 0
for a, b, c, d in product(R, repeat=4):
    if (a or b) and a * a + b * b == c * c + d * d and a * c + b * d == 0:
        T = times(swapped, flip([[a, b], [c, d]])); found += T[0][1] == T[1][0] == 0 and T[0][0] * 2 == T[1][1] and T[0][0] > 0
check("H6 a lopsided tie, arrows 1 and 2, has no far turn that undoes the exchange", found == 0, "all turns with entries up to 8")
print(f"\n{n_pass}/{total} pass")
json.dump({"ties": len(TIES), "exchanges": cases, "moved": moved}, open(os.path.join(at, "results.json"), "w"), indent=1)
raise SystemExit(n_pass != total)
