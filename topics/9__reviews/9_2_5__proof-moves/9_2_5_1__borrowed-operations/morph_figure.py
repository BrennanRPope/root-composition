"""Picture of the morph move for 9.2.5.1. Run: python3 morph_figure.py (needs matplotlib and numpy).

morph.png, top row: the continuous form. A loop that goes once round zero is blended into a squashed loop,
shown at t = 0, 1/3, 2/3 and 1. Zero is the red cross; the blend never reaches it, so the loop goes once round
at every t.
Bottom row: the finite form. The same blend at four keyframes, each a closed shape of 24 points. A grey leash
joins each point to the same point in the next frame; every leash turns the point by less than a quarter turn as
seen from zero, which is what Lean's `morph` asks, and the turn count (1) is the same in every frame.
The second panel of the bottom row checks, for the plotted points, the quarter-turn conditions the Lean
theorem needs, on a circle of 64 steps.
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
OUT.mkdir(exist_ok=True)


def start(s):
    return 1.6 * np.cos(s) + 1j * 1.6 * np.sin(s)


def end(s):
    return (0.45 + 0.85 * np.cos(s)) + 1j * (0.45 * np.sin(s) + 0.12 * np.sin(2 * s))


def blend(t, s):
    return (1 - t) * start(s) + t * end(s)


def turns(z):
    a = np.unwrap(np.angle(np.append(z, z[0])))
    return (a[-1] - a[0]) / (2 * np.pi)


P = 64  # steps round the circle, as in the Lean theorem
s_fine = np.linspace(0, 2 * np.pi, 400, endpoint=False)
s_key = np.linspace(0, 2 * np.pi, 24, endpoint=False)
ts = [0, 1 / 3, 2 / 3, 1]

fig, axes = plt.subplots(2, 4, figsize=(13, 6.6))
for ax, t in zip(axes[0], ts):
    z = blend(t, s_fine)
    ax.fill(z.real, z.imag, color="#cfe0f3")
    ax.plot(np.append(z.real, z.real[0]), np.append(z.imag, z.imag[0]), color="#1f5fa8", lw=2)
    ax.plot(0, 0, "x", color="#c0392b", ms=11, mew=3)
    ax.set_title(f"t = {t:.2f}: goes round zero {round(turns(z))} time", fontsize=10)
for ax in axes[0]:
    ax.set_xlim(-2, 2); ax.set_ylim(-2, 2); ax.set_aspect("equal"); ax.set_xticks([]); ax.set_yticks([])
axes[0][0].set_ylabel("continuous form\n(blend parameter t)", fontsize=10)


def reading(z):
    return np.round(np.angle(z) / (2 * np.pi) * P).astype(int) % P


def short(d):
    return (d + P // 2) % P - P // 2


N = len(s_key)
frames = [blend(t, s_key) for t in ts]
ok = True
for f in frames:
    r = reading(f)
    ok &= all(abs(4 * short(r[(i + 1) % N] - r[i])) < P for i in range(N))
for f, g in zip(frames, frames[1:]):
    ok &= all(abs(4 * short(reading(g)[i] - reading(f)[i])) < P for i in range(N))

ax = axes[1][0]
cols = ["#1f5fa8", "#3c8dbc", "#7fb3d5", "#a9cce3"]
for k, f in enumerate(frames):
    ax.plot(np.append(f.real, f.real[0]), np.append(f.imag, f.imag[0]), "o-", color=cols[k], ms=4, lw=1.2,
            label=f"frame {k}")
for f, g in zip(frames, frames[1:]):
    for a, b in zip(f, g):
        ax.plot([a.real, b.real], [a.imag, b.imag], color="#999999", lw=0.8)
ax.plot(0, 0, "x", color="#c0392b", ms=11, mew=3)
ax.set_xlim(-2, 2); ax.set_ylim(-2, 2); ax.set_aspect("equal"); ax.set_xticks([]); ax.set_yticks([])
ax.set_ylabel("finite form\n(keyframes, leashes)", fontsize=10)
ax.legend(fontsize=7, loc="lower left")
ax.set_title("4 frames of 24 points", fontsize=10)

ax = axes[1][1]
ax.axis("off")
lines = ["Checked for these points,", f"read on a circle of {P} steps:", "",
         "each step along a frame", "  < a quarter turn: " + ("yes" if ok else "NO"),
         "each leash between frames", "  < a quarter turn: " + ("yes" if ok else "NO"), "",
         "turn count in every frame: " + ", ".join(str(round(turns(f))) for f in frames)]
ax.text(0.02, 0.95, "\n".join(lines), va="top", family="monospace", fontsize=9.5)

ax = axes[1][2]
ax.axis("off")
sig = ["morph (finite, Lean):", "",
       "inputs   two closed shapes P, Q of n", "         readings on a p-step circle", "",
       "needs    every step of P and of Q,", "         and every leash P i → Q i,",
       "         less than a quarter turn", "",
       "gives    turnSum Q = turnSum P"]
ax.text(0.0, 0.95, "\n".join(sig), va="top", family="monospace", fontsize=9.5)
ax = axes[1][3]
ax.axis("off")
sig2 = ["morph (continuous, on the page):", "",
        "inputs   a blend H(t, s) of closed", "         curves, t and s in [0, 1]", "",
        "needs    H(t, s) ≠ 0 for every t, s", "",
        "gives    turns at t = 0", "         = turns at t = 1"]
ax.text(0.0, 0.95, "\n".join(sig2), va="top", family="monospace", fontsize=9.5)

fig.suptitle("morph: the zero (red cross) is never crossed, so the turn count is kept", fontsize=12)
fig.tight_layout()
fig.savefig(OUT / "morph.png", dpi=130)
print("conditions hold:", ok, "| turn counts:", [round(turns(f)) for f in frames])
