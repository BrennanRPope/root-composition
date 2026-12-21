"""Round 71: why like charges repel and like masses attract. One settled table of the neighbour pull; left, two
sources holding counts (charge): like counts cost more close together (repel), opposite less (attract); right, two
sources holding values (a mass's clock offset): like values cost less close together (attract), opposite more."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import runpy, io, contextlib

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

with contextlib.redirect_stdout(io.StringIO()):
    g = runpy.run_path(str(here / "like_sign.py"))
ds = list(range(1, 13))
fig, (a1, a2) = plt.subplots(1, 2, figsize=(12, 4.6))
a1.plot(ds, [g["Wc"](1, 1, d) for d in ds], "o-", color="#b04040", label="like counts: falls apart, so they repel")
a1.plot(ds, [g["Wc"](1, -1, d) for d in ds], "s-", color="#2a5aa0", label="opposite counts: they attract")
a1.set_title("held counts (charge, a kept turn)", fontsize=11)
a2.plot(ds, [g["Wv"](1, 1, d) for d in ds], "o-", color="#2a7a2a", label="like values: rises apart, so they attract")
a2.plot(ds, [g["Wv"](1, -1, d) for d in ds], "s-", color="#d07a10", label="opposite values: they repel")
a2.set_title("held values (mass, a clock's offset)", fontsize=11)
for ax in (a1, a2):
    ax.set_xlabel("distance between the two sources (cells)"); ax.set_ylabel("spring energy of the settled field")
    ax.legend(fontsize=9)
    for sp in ("top", "right"):
        ax.spines[sp].set_visible(False)
fig.suptitle("one neighbour pull, two signs: what the source holds fixed decides", fontsize=12)
fig.tight_layout()
save_small(fig, here / "figures" / "like_sign.png")
