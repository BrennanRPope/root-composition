"""Round 70: Coulomb's law from the centre's turn. Left: the steady field of one charge on a grid, along an axis, on
log scales: on a 3D grid it falls as one over r squared, on a 2D grid as one over r. Right: the flux through cube
shells around the charge is the whole charge at every size, so the shell-averaged field is the charge over the shell's
face count, 6(2r + 1) squared."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np, runpy, io, contextlib

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

with contextlib.redirect_stdout(io.StringIO()):
    g = runpy.run_path(str(here / "coulomb.py"))
E, E2, phi, c = g["E"], g["E2"], g["phi"], g["c"]
fig, (a1, a2) = plt.subplots(1, 2, figsize=(12, 4.8))
r = np.arange(1, 25) + 0.5
a1.loglog(r, E[1:25], "o", ms=4, color="#2a5aa0", label="3D grid")
a1.loglog(r, E[10] * (10.5 / r) ** 2, color="#2a5aa0", lw=0.8, ls="--", label="one over r squared")
r2 = np.arange(1, 30) + 0.5
a1.loglog(r2, E2[1:30], "s", ms=4, color="#d07a10", label="2D grid")
a1.loglog(r2, E2[10] * (10.5 / r2), color="#d07a10", lw=0.8, ls="--", label="one over r")
a1.set_xlabel("distance from the charge (cells)"); a1.set_ylabel("field along an axis"); a1.legend(fontsize=9)
a1.set_title("the power is one less than the dimension", fontsize=11)
rs = np.arange(1, 31)
fl = [g["shell_flux"](phi, c, k) for k in rs]
a2.plot(rs, fl, "o-", color="#2a7a2a", ms=4, label="flux through the shell (the whole charge)")
a2b = a2.twinx()
a2b.semilogy(rs, [f / (6 * (2 * k + 1) ** 2) for k, f in zip(rs, fl)], "^", color="#555", ms=4, label="average field")
a2b.semilogy(rs, [1 / (6 * (2 * k + 1) ** 2) for k in rs], color="#555", lw=0.8)
a2.set_ylim(0, 1.3); a2.set_xlabel("shell half-width r (cells)"); a2.set_ylabel("flux")
a2b.set_ylabel("average field: one over 6(2r + 1) squared")
a2.legend(loc="lower left", fontsize=9)
a2.set_title("every shell carries the whole charge, exactly", fontsize=11)
for ax in (a1,):
    for sp in ("top", "right"):
        ax.spines[sp].set_visible(False)
fig.tight_layout()
save_small(fig, here / "figures" / "coulomb.png")
