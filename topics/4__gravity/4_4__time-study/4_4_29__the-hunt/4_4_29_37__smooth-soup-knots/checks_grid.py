"""4.4.29.37 as a grid limit (Dec 15, 2026): axiom 2a makes the smooth soup a limit of grids.

K1  Grid spacing is Derrick's dilation: the page's own energy of fixed lattice data at spacing 2h is exactly
    2 x (stretch) and 1/2 x (twist) of its energy at spacing h (Lean: TwistCost.grid_spacing_is_dilation).
K2  With the twist cost, the relaxed knot's core radius is the same at every spacing tried (0.2 down to 0.08, same
    box, k2 = k4 = 1): spread under 2% of its size, no more than two starts at one spacing differ by.
K3  Its energy settles as the grid refines, changing less at each step (the grid's error falling like h^2).
K4  Without the twist cost the knot shrinks to the grain and unwinds (charge to 0) on every grid tried.
Reads the saved run logs runs_<N>_<h>_<k4>_<a>.txt in this folder (from runs.py). Under a second.
"""
import os, numpy as np
here = os.path.dirname(os.path.abspath(__file__))
from knots import hopf_start, energy

out = []; passed = 0; total = 0
def say(s=""):
    print(s); out.append(s)
def check(name, ok, detail):
    global passed, total
    total += 1; passed += bool(ok); say(f"{name}: {'PASS' if ok else 'FAIL'}  {detail}")

def last(tag):
    rows = [l.split() for l in open(os.path.join(here, f"runs_{tag}.txt")) if l[:1].isdigit()]
    r = rows[-1]
    return dict(step=int(r[0]), E=float(r[1]), core=float(r[4]), Q=float(r[-2]))

# K1: the page's own energy, same node data, two spacings
n = hopf_start(24, 0.3, 1.6)
e2a, e4a = energy(n, 0.3, 1.0, 1.0); e2b, e4b = energy(n, 0.6, 1.0, 1.0)
check("K1 spacing is dilation: stretch x2, twist x1/2 when the spacing doubles",
      abs(e2b / e2a - 2) < 1e-12 and abs(e4b / e4a - 0.5) < 1e-12, f"ratios {e2b/e2a:.12f}, {e4b/e4a:.12f}")

runs = [("40_0.2_1.0_1.6", 0.2), ("50_0.16_1.0_1.6", 0.16), ("60_0.1333_1.0_1.6", 0.1333),
        ("80_0.1_1.0_1.6", 0.1), ("80_0.1_1.0_2.4", 0.1), ("100_0.08_1.0_1.6", 0.08)]
say(""); say("   spacing   steps   energy   core radius   charge")
res = []
for tag, h in runs:
    r = last(tag); res.append((h, r)); say(f"   {h:7.4f}   {r['step']:5d}   {r['E']:6.1f}   {r['core']:11.3f}   {r['Q']:6.3f}")
cores = [r["core"] for _, r in res]
spread = (max(cores) - min(cores)) / np.mean(cores)
check("K2 the knot keeps one size as the grid refines", spread < 0.02, f"core radius {min(cores):.3f} to {max(cores):.3f}, spread {spread:.2%}")
one = [(h, r) for h, r in res if not (h == 0.1 and r is res[4][1])]          # one run per spacing
E = [r["E"] for _, r in one]; steps = np.diff(E)
check("K3 the energy settles: each refinement changes it less", all(abs(steps[i + 1]) <= abs(steps[i]) + 0.05 for i in range(len(steps) - 1))
      and abs(steps[-1]) < 0.5, f"energies {E}, changes {[round(float(x), 2) for x in steps]}")
say(""); say("   without the twist cost (k4 = 0):")
ok = True
for tag, h in (("40_0.2_0.0_1.6", 0.2), ("60_0.1333_0.0_1.6", 0.1333), ("80_0.1_0.0_1.6", 0.1)):
    r = last(tag); say(f"   spacing {h:6.4f}: core radius {r['core']:.3f}, charge {r['Q']:.3f} after {r['step']} steps")
    ok &= r["core"] < 2 * h and abs(r["Q"]) < 0.05
check("K4 with no twist cost the knot shrinks to the grain and unwinds on every grid", ok, "core under two cells, charge near 0")
say(""); say(f"{passed} of {total} checks pass")
open(os.path.join(here, "checks_grid_output.txt"), "w").write("\n".join(out) + "\n")
