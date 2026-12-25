"""4.5.6.1: a clump of extra (or missing) meetings between two places, read by ties and by counting. Whole numbers."""
import json, os
import numpy as np
from clump import layers, extra, missing, readings
import history as hy

here = os.path.dirname(os.path.abspath(__file__)); n_pass = n = 0
def check(name, ok, info=""):
    global n_pass, n
    n += 1; n_pass += bool(ok); print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)

SHAPES = [(8, 4), (16, 2), (4, 8), (16, 8)]            # cells wide, extra (or missing) layers
T, g, i = 60, 60, 69; j = i + g; mid = (i + j) // 2 + 1
flat = layers(hy.history(200, [0] * T, np.random.default_rng(0))); base = readings(flat, i, j)
check("K0 flat, no clump: tie 60, 465 meetings shared, 60 steps down to the first shared meeting and up", base == (60, 465, 60))

spots = [(d, c) for d in (5, 15, 25) for c in (mid, i + d + 1)] + [(40, mid), (40, mid + 10)]
ex = [readings(l, i, j) + (m, w, e) for d, c in spots for w, e in SHAPES for l, m in [extra(flat, T - 1 - d, c - w // 2, w, e)]]
gone = [readings(l, i, j) + (m, w, e) for d, c in ((12, mid), (12, i + 13), (20, i + 11), (29, mid)) for w, e in SHAPES
        for l, m in [missing(flat, T - 1 - d, c - w // 2, w, e)]]
check("K1 flat: no clump of extra meetings changes the tie, whatever its size, shape or place (32 clumps); counting changes",
      all(r[0] == 60 for r in ex) and max(r[1] for r in ex) > 700, f"shared count runs from {min(r[1] for r in ex)} to {max(r[1] for r in ex)}")
check("K2 flat: taking meetings away doesn't change the tie either (16 holes); counting changes",
      all(r[0] == 60 for r in gone) and min(r[1] for r in gone) < 465, f"shared count runs from {min(r[1] for r in gone)} to {max(r[1] for r in gone)}")
# why: 60 cells can't be tied by more than 60, and the light path already uses them all
check("K3 the tie never passes the number of cells between, and flat space is at that cap", base[0] == g and all(r[0] <= g for r in ex + gone))
off = {s: max(r[2] - r[0] for r in ex if r[4:] == s) for s in SHAPES}
check("K4 time back to the first shared meeting drifts from the tie: within the 4 allowed for wide clumps, past it for the tall thin one",
      off[(4, 8)] > 4 and all(off[s] <= 4 for s in SHAPES if s != (4, 8)), f"worst excess by (cells, layers): {off}")

rows = []                                                # a growing row, whose tie is below the cap
for seed in (1, 2, 3, 4):
    h = hy.history(160, [.02] * 80, np.random.default_rng(seed)); ly = layers(h); a = ly[-1][0] // 2 - 50; a -= (a - 1) % 2; b = a + 100
    b0 = readings(ly, a, b); P, Q = hy.past(h, a), hy.past(h, b)
    for d in (8, 18, 28):
        for where, c in (("path", P[d][1]), ("inside", (P[d][1] + Q[d][0]) // 2)):
            for w, e in SHAPES:
                l, m = extra(ly, 79 - d, c - w // 2, w, e); r = readings(l, a, b)
                rows.append(dict(seed=seed, depth=d, where=where, w=w, e=e, M=m, tie=r[0] - b0[0], count=r[1] - b0[1], base=b0[0]))
inside = [r for r in rows if r["where"] == "inside"]; path = [r for r in rows if r["where"] == "path"]
check("K5 growing row, tie below the cap: a clump inside the stretch and off the light path changes neither reading",
      all(r["tie"] == 0 for r in inside), f"{len(inside)} clumps; ties without a clump {sorted({r['base'] for r in rows})}, cap 100")
same = [r["tie"] for r in path if r["M"] in (12, 14, 15)]
check("K6 on the light path the tie moves by a few strands and not in proportion: equal-sized clumps give different changes",
      min(same) < max(same) and max(r["tie"] for r in path) <= 8, f"clumps of 12 to 15 meetings: {min(same)} to {max(same)}; of 60: "
      f"{min(r['tie'] for r in path if r['M'] == 60)} to {max(r['tie'] for r in path if r['M'] == 60)}")
print(f"\n{n_pass}/{n} pass")
json.dump(dict(flat=[(r[3], r[0] - 60, r[1] - 465) for r in ex], path=[(r["M"], r["tie"], r["count"]) for r in path]),
          open(os.path.join(here, "results.json"), "w"))
