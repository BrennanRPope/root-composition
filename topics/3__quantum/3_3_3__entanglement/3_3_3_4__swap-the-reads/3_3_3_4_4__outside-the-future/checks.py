"""3.3.3.4.4: two pairs, every way of relating their four ends, every future, run outright; then the count, against a run of every start. Whole numbers only."""
import json, os
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import lcm

here = os.path.dirname(os.path.abspath(__file__)); n_pass = total = 0
def check(name, ok, info=""):
    global n_pass, total
    total += 1; n_pass += bool(ok); print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)

E = [(p, d) for p in (0, 1) for d in (0, 1)]
K = {0: ((2, 1), (2, 0)), 1: ((1, 2), (0, 2))}; n = 2                       # agreement counts out of n, pair 0's past a score of 2
STARTS = [((c, u), (d, w)) for c in (0, 1) for u in range(n) for d in (0, 1) for w in range(n)]
def run(order, rule, start, k=K):
    rec = {}
    for p, d in order:
        s = rule((p, d), rec); far = rec.get((p, 1 - d)); coin, num = start[p]
        if far is None: v = coin ^ d
        else: a, b = (far[1], s) if d else (s, far[1]); v = far[0] ^ (not num < k[p][a][b])
        rec[p, d] = (int(v), s)
    return rec
def wired(before, base):                                                    # an end's setting: its own, turned by every value behind it
    return lambda e, rec: (base[e] + sum(rec[x][0] for x in E if (x, e) in before and x in rec)) % 2
def tables(order, rule, keep): return sorted(tuple(r.get(e) for e in keep) for s in STARTS for r in [run(order, rule, s)])
def is_legal(o, before): return not any((y, x) in before for i, x in enumerate(o) for y in o[i + 1:])
def one(bits):
    arrows = [(x, y) for x in E for y in E if x != y]; before = {a for i, a in enumerate(arrows) if bits >> i & 1}
    orders = [o for o in permutations(E) if is_legal(o, before)]; same = shown = moved = loose = 0
    if not orders: return 0, 0, 0, 0
    base = dict.fromkeys(E, 0)
    for r in range(1, 4):
        for fut in combinations(E, r):
            keep = [e for e in E if e not in fut]; other = {**base, **{e: 1 for e in fut}}
            fewer = [e for e in orders[-1] if e in keep or e != fut[-1]]     # the second history also leaves an event of the future out
            a, b = (orders[0], wired(before, base)), (fewer, wired(before, other))
            differ = tables(*a, keep) != tables(*b, keep)
            if all(y in fut for x, y in before if x in fut):
                same += 1; shown += differ
                moved += any(run(*a, s)[e] != run(*b, s)[e] for s in STARTS for e in keep)
            else: loose += differ
    return same, shown, moved, loose

if __name__ == "__main__":
    with ProcessPoolExecutor(4) as ex: R = [sum(c) for c in zip(*ex.map(one, range(1 << 12), chunksize=64))]
    check("O1 two pairs, every relation with a legal order, every future: no table outside it changes, other settings and other events inside", R[0] and R[1] == 0, f"{R[0]} histories, {R[1]} changed")
    check("O2 while a value outside does change in some start of many of them", R[2] > 0, f"{R[2]} histories")
    check("O3 and the word future is needed: leave out something that comes after, and tables do change", R[3] > 0, f"{R[3]} histories")
    seen = bad = 0
    y_first = lambda x: lambda e, rec: x.get(e, 0)
    for m in (1, 2, 3, 4):
        starts = [((c, u), (d, w)) for c in (0, 1) for u in range(m) for d in (0, 1) for w in range(m)]
        for k00, k01, k10, k11 in product(range(m + 1), repeat=4):
            if k00 + k01 + k10 <= 2 * m + k11: continue
            k = {0: ((k00, k01), (k10, k11)), 1: ((m, 0), (0, m))}; some = 0
            for b, gap in ((0, abs(k00 - k10)), (1, abs(k01 - k11))):
                got = sum(run(E, y_first({(0, 1): b}), s, k)[0, 1][0] != run(E, y_first({(0, 0): 1, (0, 1): b}), s, k)[0, 1][0] for s in starts)
                bad += got != 2 * gap * (2 * m); some += got; seen += 1
            bad += not some
    check("O4 past a score of 2 the far value moves in exactly 2 |k(a0,b) - k(a1,b)| (2n) starts, and for one b in more than none", bad == 0, f"{seen} counts for n = 1 to 4, a second pair beside")
    size = lambda u: u[0] ** 2 + u[1] ** 2; MENU = [(1, 0), (1, 1), (12, 5), (12, -5)]; N = lcm(*map(size, MENU)); BOX = N * N
    agree = lambda u, v: (u[0] * v[0] + u[1] * v[1]) ** 2 * (N // size(u)) * (N // size(v))
    part = [F(abs(agree(MENU[0], v) - agree(MENU[1], v)), BOX) for v in MENU[2:]]
    check("O5 at 478/169 the far value moves in 1 of 338 starts at (12, 5) and in 239 of 338 at (12, -5)", part == [F(1, 338), F(239, 338)])
    print(f"\n{n_pass}/{total} pass")
    json.dump({"histories": R[0], "tables_changed": R[1], "value_moved": R[2], "not_a_future_changed": R[3], "counts": seen, "parts": [str(p) for p in part]}, open(os.path.join(here, "results.json"), "w"), indent=1)
    raise SystemExit(n_pass != total)
