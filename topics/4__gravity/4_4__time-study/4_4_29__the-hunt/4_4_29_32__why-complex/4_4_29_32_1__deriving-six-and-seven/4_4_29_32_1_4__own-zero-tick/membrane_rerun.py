"""Round 81, Part 1 rerun after its miss, reported apart: the first smooth wall (width one cell) let one box's
pattern tunnel into the other when the two boxes had the same width, and kept energy only to two parts in ten thousand
in the small boxes. Rerun with the wall twice as wide (width two cells, same strength) and sub-steps of one hundredth of
a tick; the tests are otherwise as fixed.

Scaling up (longer or larger runs, for a faster machine): the settling runs are R1 to R3 below. Worth running longer:
R2 for 100 swings instead of 20, and R2 with boxes 400 and 800 cells wide (change L and x0 in the table, keeping x0 at
two fifths of L), to see whether the swing ever drains with the opaque wall; and R3 for 200 swings, to time how often
the swing comes back. Keep SW = 2.0, DT = 0.01 and the wall strength KW = 20 from membrane.py, and keep the energy check.
A run of 20 swings on 200 cells takes about five minutes here; time grows with swings times width squared."""
import sys, pathlib
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).parent))
import membrane as mb
mb.SW = 2.0; mb.DT = 0.01
from membrane import Wall, fill, run, swings

out = {}
for x0 in (100.0, 90.0):
    wall = Wall(200, x0); mb.fill(wall, 1.0, 0.0, False, np.random.default_rng(0))
    right = wall.i > x0 + 8
    t, x, dev = mb.run(wall, 1.0, 20000, fixed=True)
    a = np.concatenate(([0.0], wall.u, [0.0]))
    k = int(x0) + 8
    eright = 0.5 * np.sum(wall.p[right] ** 2) + 0.5 * mb.C2 * np.sum(np.diff(a)[k:] ** 2)
    print("  wall held still at %.0f, one box's lowest pattern, 20 000 ticks: share leaked %.2e; energy kept within %.1e"
          % (x0, eright / wall.energy(), dev))
devs = []
for name, (L, x0, spread, nsw) in {"R1": (200, 80, False, 20), "R2": (200, 80, True, 20),
                                    "R3": (40, 16, True, 40)}.items():
    wall = Wall(L, float(x0)); a_, b_ = x0, L - x0
    EL, ER = 1 / a_, 1 / b_; s_ = EL + ER
    mb.fill(wall, EL / s_, ER / s_, spread, np.random.default_rng(1))
    t, x, dev = mb.run(wall, 100.0, nsw * 1.15 * 4400 * L / 200)
    sw = mb.swings(t, x); devs.append(dev); out[name] = (t, x, sw)
    rel = sw / sw[:2].mean(); below = np.where(rel < 0.25)[0]
    back = bool(below.size and (rel[below[0]:] > 0.5).any()); last = rel[-2:].mean()
    verdict = {"R1": "passes: does not settle" if last >= 0.9 else "FAILS",
               "R2": "passes: settles and stays settled" if last < 0.25 and below.size and not back else "FAILS",
               "R3": "passes: the settling undoes itself" if below.size and back else "FAILS"}[name]
    print("  %s: %d swings; last two over first two %.3f; lowest %.3f; after first below a quarter, highest %s; "
          "energy kept within %.1e -> %s" % (name, len(sw), last, rel.min(),
                                             ("%.3f" % rel[below[0]:].max()) if below.size else "never below", dev, verdict))
print("  energy within one part in ten thousand in every run: %s" % (max(devs) <= 1e-4))
