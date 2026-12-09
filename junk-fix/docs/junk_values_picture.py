"""Draws junk-values.svg: Mathlib's log and 1/x, with the value each gives where it has no answer."""
import numpy as np
import matplotlib
matplotlib.use("Agg")
matplotlib.rcParams["svg.hashsalt"] = "junkfix"
import matplotlib.pyplot as plt

fig, axes = plt.subplots(1, 3, figsize=(11, 3.4))
blue, red = "#2a6fdb", "#d1495b"

ax = axes[0]
x = np.linspace(0.02, 4, 400)
ax.plot(x, np.log(x), color=blue, lw=2, label="log x")
ax.plot(-x, np.log(x), color=red, lw=2, ls="--", label="Mathlib: log x = log |x|")
ax.plot([0], [0], "o", color=red, ms=8, label="Mathlib: log 0 = 0")
ax.set_title("Real.log")

ax = axes[1]
x = np.linspace(0.12, 4, 400)
ax.plot(x, 1 / x, color=blue, lw=2, label="1 / x")
ax.plot(-x, -1 / x, color=blue, lw=2)
ax.plot([0], [0], "o", color=red, ms=8, label="Mathlib: 1 / 0 = 0")
ax.set_ylim(-6, 6)
ax.set_title("division")

ax = axes[2]
x = np.linspace(0, 4, 400)
ax.plot(x, np.sqrt(x), color=blue, lw=2, label="√x")
ax.plot(-x, 0 * x, color=red, lw=3, label="Mathlib: √x = 0 for x < 0")
ax.set_title("Real.sqrt")

for ax, loc in zip(axes, ["lower left", "lower right", "lower right"]):
    ax.axhline(0, color="#888", lw=0.6)
    ax.axvline(0, color="#888", lw=0.6)
    ax.set_xlim(-4, 4)
    ax.legend(loc=loc, fontsize=8, frameon=False)
    ax.spines[["top", "right"]].set_visible(False)
axes[0].set_ylim(-4, 2)
axes[2].set_ylim(-1, 2.2)
fig.suptitle("Junk values: the blue curves are the real functions; red is what Mathlib returns where there is no answer",
             fontsize=10)
fig.tight_layout()
fig.savefig("junk-values.svg", metadata={"Date": None})
