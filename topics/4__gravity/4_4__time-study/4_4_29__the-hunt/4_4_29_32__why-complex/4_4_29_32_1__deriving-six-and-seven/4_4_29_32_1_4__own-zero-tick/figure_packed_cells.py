"""Round 76: rounds 70 to 74 on close-packed cells. Left: the settled field of one count along a direction on the
face-centred grid (rhombic dodecahedron cells), the body-centred grid (truncated octahedron cells) and the cubic grid,
on log scales, all falling as one over the distance squared. Right: on the face-centred grid, random turns on links
add to whole turns round every tetrahedron and every octahedron of the dual."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np, math, runpy, io, contextlib, sys

import pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

sys.argv = ["packed_cells.py", "40"]
with contextlib.redirect_stdout(io.StringIO()):
    g = runpy.run_path(str(here / "packed_cells.py"))
fig, (a1, a2) = plt.subplots(1, 2, figsize=(12, 4.8))
for name, d, dn, col in (("face-centred", (1, 1, 0), math.sqrt(2), "#2a7a2a"), ("body-centred", (1, 1, 1), math.sqrt(3), "#d07a10"),
                         ("cubic", (1, 0, 0), 1.0, "#2a5aa0")):
    phi = g["phis"][name]; ks = range(1, 15)
    E = [(g["at"](phi, tuple(k * c for c in d)) - g["at"](phi, tuple((k + 1) * c for c in d))) / dn for k in ks]
    r = [(k + 0.5) * dn for k in ks]
    a1.loglog(r, E, "o-", ms=3, color=col, label=name)
rr = np.array([2, 25]); a1.loglog(rr, 0.08 * (rr / 2.0) ** -2, "k--", lw=0.8, label="one over r squared")
a1.set_xlabel("distance from the count"); a1.set_ylabel("field along a direction"); a1.legend(fontsize=9)
a1.set_title("the inverse square on all three grids", fontsize=11)
NT = g["NT"]
for i, (name, cs, col) in enumerate((("tetrahedra", g["tcounts"], "#2a7a2a"), ("octahedra", g["oct_"], "#b04040"))):
    vals = [c // NT for c in cs]; ks = sorted(set(vals))
    a2.bar([k + (i - 0.5) * 0.4 for k in ks], [vals.count(k) / len(vals) for k in ks], width=0.4, color=col, label=name)
a2.set_xlabel("face turns round a dual cell (whole turns)"); a2.set_ylabel("share of cells"); a2.legend(fontsize=9)
a2.set_title("magnetic counts: whole in every tetrahedron and octahedron", fontsize=11)
for ax in (a1, a2):
    for sp in ("top", "right"):
        ax.spines[sp].set_visible(False)
fig.tight_layout()
save_small(fig, here / "figures" / "packed_cells.png")
