"""Round 74: why one count is electric and the other magnetic. Left: sources of a level's drops at cells take whatever
values the levels give (electric type, on the grid's cells). Right: the face turns round each cube add to whole turns
(magnetic type, on the dual grid's points), only small whole counts occurring, and both totals over a closed grid are
zero."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import runpy, io, contextlib

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

with contextlib.redirect_stdout(io.StringIO()):
    g = runpy.run_path(str(here / "electric_magnetic.py"))
fig, (a1, a2) = plt.subplots(1, 2, figsize=(12, 4.6))
a1.hist(g["src"], bins=40, color="#2a5aa0")
a1.set_xlabel("what a cell sends out (any amount)"); a1.set_ylabel("cells")
a1.set_title("a level's drops: sources on cells, any size (electric type)", fontsize=11)
cnt = list(g["counts"].values()); ks = sorted(set(cnt))
a2.bar(ks, [cnt.count(k) for k in ks], color="#b04040", width=0.5)
a2.set_xlabel("face turns round a cube (whole turns)"); a2.set_ylabel("cubes"); a2.set_xticks(ks)
a2.set_title("turns on links: counts in cubes, always whole (magnetic type)", fontsize=11)
for ax in (a1, a2):
    for sp in ("top", "right"):
        ax.spines[sp].set_visible(False)
fig.suptitle("the level sits on the grid and the turn on its dual: the electric and magnetic counts", fontsize=12)
fig.tight_layout()
save_small(fig, here / "figures" / "electric_magnetic.png")
