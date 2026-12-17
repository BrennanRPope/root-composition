"""Figure for 4.4.29.32.1.4 round 2: a cubic pull passes the wall; a built pull at strength 1 rides it; strength 2 blows up."""
import numpy as np
import io
from PIL import Image


def save_small(fig, path, **kw):
    """Save a figure as a 256-colour palette PNG (the repo's figure rule)."""
    buf = io.BytesIO()
    fig.savefig(buf, format="png", **kw)
    Image.open(buf).convert("RGB").quantize(256).save(path, optimize=True)


import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

N, T = 41, 16


def run(pull, x, y):
    rows = [x[:]]
    for _ in range(T):
        x, y = [2 * x[i] - y[i] + pull(x, i) for i in range(N)], x
        rows.append(x[:])
    return np.array(rows, float)


cubic = lambda x, i: (x[(i + 1) % N] - x[i]) ** 3 + (x[i - 1] - x[i]) ** 3
lap = lambda n: (lambda x, i: n * (x[(i + 1) % N] - 2 * x[i] + x[i - 1]))
x0 = [0] * N; x0[20] = 2; y0 = [0] * N; y0[19] = y0[21] = 1

fig, ax = plt.subplots(1, 3, figsize=(15, 4.8))
panels = [(run(cubic, [0.0] * 20 + [0.6] + [0.0] * 20, [0.0] * 20 + [0.6] + [0.0] * 20),
           "Cubic pull: undone exactly, stays inside the wall,\nbut isn't a meeting"),
          (run(lap(1), x0, y0), "Built pull, strength 1: the bump rides\nthe wall, one cell per tick"),
          (run(lap(2), x0, y0), "Built pull, strength 2: blows up")]
for a, (M, title) in zip(ax, panels):
    show = np.sign(M) * np.log10(1 + np.abs(M))
    lim = np.abs(show).max()
    a.imshow(show, origin="lower", cmap="RdBu_r", vmin=-lim, vmax=lim, aspect="auto", extent=(-20.5, 20.5, -0.5, T + 0.5))
    t = np.arange(T + 1)
    a.plot(t, t, "k--", lw=0.8); a.plot(-t, t, "k--", lw=0.8)
    a.set_xlim(-20.5, 20.5); a.set_ylim(-0.5, T + 0.5)
    a.set_xlabel("cell"); a.set_ylabel("tick"); a.set_title(title, fontsize=10)
fig.text(0.5, -0.02, "Colour: the cell's value (log scale, red up, blue down). Dashed: one cell per tick, the wall.",
         ha="center", fontsize=9)
fig.tight_layout()
save_small(fig, "figures/pull_meeting.png", dpi=110, bbox_inches="tight")
