"""3.3.3.4.9: a lopsided tie read k tilts away. Fractions only: explicit logs with both write orders, and what a grid of other rules does."""
import json, os
from fractions import Fraction as F
from math import lcm
at = os.path.dirname(os.path.abspath(__file__)); n_pass = total = 0; HALF = F(1, 2)
def check(name, ok, info=""):
    global n_pass, total
    total += 1; n_pass += bool(ok); print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)
def heights(x, top):
    """Heights of a point that starts at 1 and turns by equal steps, the first step ending at height x."""
    h = [F(1), x]
    while len(h) <= top: h.append(2 * x * h[-1] - h[-2])
    return lambda k: h[abs(k)]
def tables(f, up, right, k):
    """Shares of (far answer, answer here), for the far questions along and across."""
    return {"along": {(1, 1): up * f(k), (1, 0): up * (1 - f(k)), (0, 1): (1 - up) * (1 - f(k)), (0, 0): (1 - up) * f(k)},
            "across": {(1, 1): right * f(k - 1), (1, 0): right * (1 - f(k - 1)), (0, 1): (1 - right) * f(k + 1), (0, 0): (1 - right) * (1 - f(k + 1))}}
def write(T, end, D):
    """A fixed log over the runs (u, v), u and v below D: this end is written first, by u; the other second, by v. Counts of the four pairs of answers."""
    p = sum(s for a, s in T.items() if a[end]); out = {}
    for one in (1, 0):
        q = sum(s for a, s in T.items() if a[end] == one); c = sum(s for a, s in T.items() if a[end] == one and a[1 - end]) / q if q else F(0)
        for two, share in ((1, c), (0, 1 - c)): n = (p if one else 1 - p) * D * share * D; assert n.denominator == 1 and (p * D).denominator == 1 and (c * D).denominator == 1; out[(one, two) if end == 0 else (two, one)] = int(n)
    return out
def runs_for(Ts):
    d = 1
    for T in Ts:
        for end in (0, 1):
            for one in (1, 0):
                q = sum(s for a, s in T.items() if a[end] == one); d = lcm(d, q.denominator, (sum(s for a, s in T.items() if a[end] == one and a[1 - end]) / q if q else F(0)).denominator)
    return d
STEPS = [F(4, 5), F(3, 5), F(1, 3), F(-5, 13)]; ok = logs = 0
for x in STEPS:
    h = heights(x, 8); f = lambda k: (1 + h(k)) / 2
    for k in range(-7, 8):
        T = tables(f, f(1), HALF, k); D = runs_for(T.values()); logs += 1
        ok += all(min(t.values()) >= 0 and write(t, 0, D) == write(t, 1, D) == {a: int(s * D * D) for a, s in t.items()} for t in T.values()) and T["along"][1, 1] + T["along"][0, 1] == T["across"][1, 1] + T["across"][0, 1]
check("A1 with shares by height, a fixed log gives one table in both write orders, and yes here is as frequent for both far questions", ok == logs, f"{logs} logs, {len(STEPS)} step sizes, up to 7 tilts away")
check("A2 the rule for heights, h(k+j) + h(k-j) = 2h(j)h(k), and the doubled tilt is a square", all(h(k + j) + h(k - j) == 2 * h(j) * h(k) and (1 + h(2 * k)) / 2 == h(k) ** 2 for x in STEPS for h in [heights(x, 12)] for j in range(6) for k in range(6)))
p, good = (1, 0), True; h = heights(F(4, 5), 8)
for k in range(9): good &= F(p[0], 5 ** k) == h(k); p = (4 * p[0] - 3 * p[1], 3 * p[0] + 4 * p[1])
check("A3 they are the heights of the turning whole-number arrow (4, 3), over 5 to the k", good)
def hidden(up, right, a, b):
    f = lambda k: (F(1), a, b)[abs(k)]; return all(up * f(k) + (1 - up) * (1 - f(k)) == right * f(k - 1) + (1 - right) * f(k + 1) for k in (-1, 0, 1))
G = [F(i, 36) for i in range(37)]; found = [(u, r, a, b) for a in G[1:-1] for u in {a, 1 - a, HALF} for r in G for b in G if hidden(u, r, a, b)]
check("A4 of all rules on a grid of 36ths, those that hide have even left and right, and f(2) = h(1)²", len(found) > 0 and all(u == a and r == HALF and b == (2 * a - 1) ** 2 for u, r, a, b in found), f"{len(found)} cases")
arc = [a for a in G if a >= HALF and hidden(a, HALF, a, 2 * a - 1)]
check("A5 reading by arc hides only where one tilt is even or sure", arc == [HALF, F(1)])
scores = []
for x in STEPS[:3]:
    h = heights(x, 3); f = lambda k: (1 + h(k)) / 2; same = lambda T: 2 * (T[1, 1] + T[0, 0]) - 1; T = {k: tables(f, f(1), HALF, k) for k in (1, -1)}
    s = same(T[1]["along"]) + same(T[-1]["along"]) + same(T[1]["across"]) - same(T[-1]["across"]); scores.append(s); good &= s == 2 + 2 * x * (1 - x)
check("A6 the four-question score of this tie is 2 + 2x(1 - x), past Bell's 2, with x the height after one tilt", good, " ".join(map(str, scores)))
print(f"\n{n_pass}/{total} pass")
json.dump({"logs": logs, "scores": [str(s) for s in scores]}, open(os.path.join(at, "results.json"), "w"), indent=1)
raise SystemExit(n_pass != total)
