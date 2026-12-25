"""3.3.3.4.3: the theorem run outright on the crossed order. The log on one side, quantum theory's amplitudes on the other. Exact, whole numbers."""
import json, os
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from itertools import product
from math import lcm, prod

here = os.path.dirname(os.path.abspath(__file__)); n_pass = n = 0
def check(name, ok, info=""):
    global n_pass, n
    n += 1; n_pass += bool(ok); print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)

size = lambda u: u[0] ** 2 + u[1] ** 2
MENU = [(1, 0), (1, 1), (12, 5), (12, -5)]; N = lcm(*map(size, MENU)); BOX = N * N
agree = lambda u, v: (u[0] * v[0] + u[1] * v[1]) ** 2 * (N // size(u)) * (N // size(v))       # of the BOX numbers, those that make the ends agree
E = [(p, d) for p in range(3) for d in (0, 1)]
crossed = lambda x, y: x[1] == 0 and y[1] == 1 and x[0] != y[0]
def legal(done=()):
    if len(done) == len(E): return [done]
    return [o for e in E if e not in done and not any(crossed(x, e) for x in E if x not in done and x != e) for o in legal(done + (e,))]
def setting(rec, e): return ((1, 0) if e[0] == 0 else (1, 1)) if e[1] == 0 else (12, 5) if rec[((e[0] + 1) % 3, 0)][0] else (12, -5)
# numbers with the same answers to every "below k?" are run once and weighted
CUTS = sorted({0, BOX} | {agree(u, v) for u in MENU[:2] for v in MENU[2:]}); PARTS = [(a, b - a) for a, b in zip(CUTS, CUTS[1:])]
STARTS = [((c, w), prod(x[1] for x in w)) for c in product((0, 1), repeat=3) for w in product(PARTS, repeat=3)]
def run(coin, num, order):
    rec = {}
    for p, d in order:
        t = setting(rec, (p, d)); far = rec.get((p, 1 - d))
        if far is None: v = coin[p] ^ d
        else: u, w = (far[1], t) if d else (t, far[1]); v = far[0] ^ (not num[p][0] < agree(u, w))
        rec[p, d] = (int(v), t)
    return tuple(rec[e] for e in E)
def table(order):
    t = Counter()
    for (c, w), weight in STARTS: t[run(c, w, order)] += weight
    return t
def quantum(v):                                                             # amplitudes of three tied pairs, written out over the 64 basis states
    rec = {e: (x, None) for e, x in zip(E, v)}; s = {e: setting(rec, e) for e in E}
    pick = lambda e: s[e] if rec[e][0] else (-s[e][1], s[e][0])
    amp = sum(prod(pick(e)[i] for e, i in zip(E, b)) for b in product((0, 1), repeat=6) if all(b[2 * p] == b[2 * p + 1] for p in range(3)))
    return tuple((rec[e][0], s[e]) for e in E), F(amp ** 2, 2 ** 3 * prod(size(s[e]) for e in E))

if __name__ == "__main__":
    O = legal(); total = (2 * BOX) ** 3
    with ProcessPoolExecutor(4) as ex: T = list(ex.map(table, O, chunksize=8))
    want = {k: p for k, p in map(quantum, product((0, 1), repeat=6)) if p}
    check("N1 three wired pairs on the crossed order: every legal write order gives one table", all(t == T[0] for t in T), f"{len(O)} orders, {total} starts each")
    check("N2 and it is quantum theory's, all 64 lists of answers, from amplitudes written out over 64 basis states", {k: F(v, total) for k, v in T[0].items() if v} == want)
    ways = {tuple(o.index((p, 0)) < o.index((p, 1)) for p in range(3)) for o in O}
    moved = sum(w for (c, u), w in STARTS if len({run(c, u, o) for o in O}) > 1)
    check("N3 while single runs do change with the order", moved > 0, f"{float(F(moved, total)):.0%} of the starts, {len(ways)} patterns of strand directions")
    corr = lambda u, v: F(2 * agree(u, v) - BOX, BOX); s = corr(MENU[0], MENU[2]) + corr(MENU[0], MENU[3]) + corr(MENU[1], MENU[2]) - corr(MENU[1], MENU[3])
    check("N4 the same menu scores 478/169", s == F(478, 169), f"{float(s):.5f}; 8 - s^2 = {8 - s * s}")
    print(f"\n{n_pass}/{n} pass")
    json.dump({"orders": len(O), "starts": total, "patterns": len(ways), "moved": float(F(moved, total)), "score": str(s)}, open(os.path.join(here, "results.json"), "w"), indent=1)
    raise SystemExit(n_pass != n)
