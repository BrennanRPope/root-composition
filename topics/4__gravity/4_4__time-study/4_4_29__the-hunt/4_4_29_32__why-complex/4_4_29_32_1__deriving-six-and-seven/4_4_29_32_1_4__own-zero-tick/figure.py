"""Figure for 4.4.29.32.1.4: the tick sees only the step; with no pull it is the dual turn; neighbour pulls give circles or hyperbolas."""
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

fig, ax = plt.subplots(1, 3, figsize=(15, 4.8))

# 1. two histories that differ only by where the zero sits tick the same way
w = 0.15
for c, col in ((0.0, "tab:blue"), (1.5, "tab:orange")):
    xs = [c + 0.0, c + 0.4]
    for _ in range(6):
        xs.append(2 * xs[-1] - xs[-2] + w)
    ax[0].plot(range(len(xs)), xs, "o-", color=col, label=f"zero moved by {c}")
ax[0].set_xlabel("tick"); ax[0].set_ylabel("entry")
ax[0].set_title("Own zero: the tick sees only the step")
ax[0].legend(loc="upper left", fontsize=9)

# 2. dual turn on (step, now): a shear
sq = np.array([[0, 0], [1, 0], [1, 1], [0, 1], [0, 0]], float) * 0.8 + [0.1, -0.4]
ax[1].fill(sq[:, 0], sq[:, 1], color="tab:blue", alpha=0.25, label="last two entries before the tick")
sh = np.c_[sq[:, 0], sq[:, 1] + sq[:, 0]]
ax[1].fill(sh[:, 0], sh[:, 1], color="tab:green", alpha=0.35, label="after: (step, now + step)")
for (s0, x0) in sq[:4]:
    ax[1].annotate("", xy=(s0, x0 + s0), xytext=(s0, x0), arrowprops=dict(arrowstyle="->", color="tab:green"))
ax[1].legend(loc="upper left", fontsize=8)
ax[1].set_xlabel("step  (now minus before)"); ax[1].set_ylabel("now")
ax[1].set_title("No pull: the tick is the dual turn 1 + ε")
ax[1].set_aspect("equal"); ax[1].set_xlim(-0.3, 1.3); ax[1].set_ylim(-0.7, 2.0)

# 3. one wave on a ring of cells pulled toward neighbours
for lam, col, lab in ((0.3, "tab:purple", "pull toward neighbours: circular"),
                      (0.0, "0.4", "no pull: dual (drifts)"),
                      (-0.15, "tab:red", "push: hyperbolic")):
    y, x = 0.0, 0.3
    pts = [(x, y)]
    for _ in range(40):
        x, y = (2 - lam) * x - y, x
        pts.append((x, y))
        if abs(x) > 3:
            break
    p = np.array(pts)
    ax[2].plot(p[:, 1], p[:, 0], ".-", color=col, label=lab, lw=1, ms=4)
ax[2].set_xlim(-2.5, 2.5); ax[2].set_ylim(-2.5, 2.5); ax[2].set_aspect("equal")
ax[2].set_xlabel("before"); ax[2].set_ylabel("now")
ax[2].set_title("A wave's tick: size 1, three planes")
ax[2].legend(loc="upper center", bbox_to_anchor=(0.5, -0.15), fontsize=8)

fig.tight_layout()
save_small(fig, "figures/own_zero_tick.png", dpi=110, bbox_inches="tight")
