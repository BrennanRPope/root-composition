"""Round 77: a test near a count. Left: how far each grid's field departs from the smooth inverse square, site by
site, against the distance from the count in cell widths; the face-centred grid is the closest to smooth. Right: the
energy held by one count in fair units (same far field, same cell volume); the cubic grid holds the least. The two
principles pick different grids, so neither chooses."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np, runpy, io, contextlib, sys

import pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent
with contextlib.redirect_stdout(io.StringIO()):
    out = runpy.run_path(str(here / "near_count.py"))["out"]
col = {"cubic": "#888888", "face-centred": "#1f77b4", "body-centred": "#d62728"}
lab = {"cubic": "cubic (cubes)", "face-centred": "face-centred (rhombic dodecahedra)",
       "body-centred": "body-centred (truncated octahedra)"}
fig, (a1, a2) = plt.subplots(1, 2, figsize=(11, 4.4), gridspec_kw={"width_ratios": [1.6, 1]})
for n, d in out.items():
    r = d["r"] / d["V"] ** (1 / 3)
    s = r < 6
    a1.scatter(r[s], 100 * np.abs(d["dep"][s]), s=9, color=col[n], alpha=0.6, label=lab[n])
a1.set_yscale("log"); a1.set_xlabel("distance from the count (cell widths)")
a1.set_ylabel("departure from smooth inverse square (%)")
a1.set_title("Near a count: closest to smooth")
for x in (1, 2, 3, 4):
    a1.axvline(x, color="#cccccc", lw=0.8, zorder=0)
a1.legend(fontsize=8)
names = list(out)
U = [out[n]["U"][0] for n in names]
a2.bar(range(3), U, color=[col[n] for n in names])
a2.axhline(3 / (20 * np.pi) * (4 * np.pi / 3) ** (1 / 3), color="k", ls="--", lw=1)
a2.text(2.45, 0.079, "smooth ball", ha="right", fontsize=8)
a2.set_xticks(range(3)); a2.set_xticklabels(["cubic", "face-\ncentred", "body-\ncentred"])
a2.set_ylim(0, 0.16); a2.set_ylabel("energy of one count (fair units)")
a2.set_title("Least energy for one count")
for i, u in enumerate(U):
    a2.text(i, u + 0.003, "%.3f" % u, ha="center", fontsize=9)
fig.tight_layout()
save_small(fig, here / "figures" / "near_count.png")
