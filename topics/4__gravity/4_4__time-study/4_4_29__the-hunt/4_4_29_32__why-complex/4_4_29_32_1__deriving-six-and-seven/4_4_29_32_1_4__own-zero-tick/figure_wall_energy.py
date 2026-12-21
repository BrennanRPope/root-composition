"""Round 79: giving walls energy. Left: a box's free wall moving out from 40 to 60 cells; the field's energy falls as
40 over the width (dotted) and the wall takes up exactly what the field gives up, so the total stays level. Right: a
free wall between two boxes swings about the balance point of round 78 (dashed): the middle for equal counts, two to
one in width for counts of four to one."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np, runpy, io, contextlib, sys

import pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent
with contextlib.redirect_stdout(io.StringIO()):
    g = runpy.run_path(str(here / "wall_energy.py"), run_name="__main__")
fig, (a1, a2) = plt.subplots(1, 2, figsize=(12, 4.4))
r = np.array(g["w1_rows"]); E0 = g["E0"]
a1.plot(r[:, 1], r[:, 2] / E0, color="#1f77b4", label="field energy")
a1.plot(r[:, 1], r[:, 3] / E0, color="#d62728", label="wall's energy")
a1.plot(r[:, 1], (r[:, 2] + r[:, 3]) / E0, color="k", label="total")
xs = np.linspace(40, 60, 50); a1.plot(xs, 40 / xs, ":", color="#888888", label="40 over the width (count kept)")
a1.set_xlabel("wall position (cells)"); a1.set_ylabel("over the starting energy")
a1.set_title("The wall takes up what the field gives up"); a1.legend(fontsize=8)
col = {(1, 1, 50.0): "#1f77b4", (4, 1, 70.0): "#d62728", (4, 1, 78.0): "#ff9896"}
for k, (ts, x, bal) in g["w2_runs"].items():
    a2.plot(ts, x, color=col[k], lw=1, label="counts %d and %d, released at %d" % (k[0], k[1], k[2]))
    a2.axhline(bal, color=col[k], ls="--", lw=0.8)
a2.set_xlabel("ticks"); a2.set_ylabel("wall position (cells)")
a2.set_title("A free wall swings about the balance"); a2.legend(fontsize=8, loc="center right")
fig.tight_layout()
save_small(fig, here / "figures" / "wall_energy.png")
