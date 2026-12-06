#!/usr/bin/env python3
"""Pictures for 4.1.5, the speed ruler. Run from this folder: python3 figures.py"""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

BLUE, ORANGE, GREEN, GREY, RED = "#0072B2", "#E69F00", "#009E73", "#777777", "#D55E00"

# ---- 1. the plane: a clock, a ruler, the walls, and a turned clock ----
fig, ax = plt.subplots(figsize=(8.0, 4.6))
t = np.linspace(0, 3.2, 200)
ax.plot(t, t, color=ORANGE, lw=2.2, label="the walls: rays of size zero (light)")
ax.plot(-t, t, color=ORANGE, lw=2.2)
s = np.linspace(-1.25, 1.25, 300)
ax.plot(np.sinh(s), np.cosh(s), color=GREY, lw=1.2, ls="--", label="size one: where one tick can land")
ax.annotate("", xy=(0, 1), xytext=(0, 0), arrowprops=dict(arrowstyle="-|>", color="black", lw=2))
ax.text(-0.1, 0.55, "the resting\nclock's tick", ha="right", va="center", fontsize=9)
for D, col, ty in [(2.0, BLUE, 0.62), (1.4, GREEN, 0.25)]:
    a, b = (D*D + 1)/(2*D), (D*D - 1)/(2*D)
    ax.plot([0, 2.6*b/a if a else 0], [0, 2.6], color=col, lw=1.0, alpha=0.5)
    ax.annotate("", xy=(b, a), xytext=(0, 0), arrowprops=dict(arrowstyle="-|>", color=col, lw=2))
    ax.plot([b, b], [0, a], color=col, lw=0.8, ls=":")
    ax.plot([0, b], [a, a], color=col, lw=0.8, ls=":")
    ax.text(1.35, ty, f"turned tick, D = {D:g}: speed = cells/ticks = {b/a:.3f}", color=col, fontsize=8.5, va="center")
ax.set_xlim(-2.0, 4.2); ax.set_ylim(0, 3.0); ax.set_aspect("equal")
ax.set_xlabel("cells of the ruler (the u part)"); ax.set_ylabel("ticks of the clock (the 1 part)")
ax.set_title("A change of frame multiplies by one value.\nIts speed is where the clock's tick lands: cells over ticks.")
ax.legend(loc="upper left", fontsize=8, frameon=False)
fig.tight_layout(); fig.savefig("figures/plane_ruler.png", dpi=150); plt.close(fig)

# ---- 2. three planes, three rules for chaining speeds ----
fig, ax = plt.subplots(figsize=(6.4, 4.4))
v = np.linspace(0, 0.99, 300)
ax.plot(v, 2*v/(1 + v*v), color=BLUE, lw=2.2, label="split plane, u² = +1: (v + w)/(1 + vw), never passes 1")
ax.plot(v, 2*v, color=GREEN, lw=2.2, label="dual plane, u² = 0: v + w (Galileo)")
vv = np.linspace(0, 0.97, 300)
ax.plot(vv, 2*vv/(1 - vv*vv), color=RED, lw=2.2, label="complex plane, u² = −1: (v + w)/(1 − vw), runs off")
ax.axhline(1, color=ORANGE, lw=1.5, ls="--"); ax.text(0.02, 1.04, "the wall: the speed every frame agrees on", color=ORANGE, fontsize=9)
ax.set_ylim(0, 2.6); ax.set_xlim(0, 1)
ax.set_xlabel("speed v of each of two changes chained (in units of the wall speed)")
ax.set_ylabel("speed of the two together")
ax.set_title("One observed fact picks the plane: is there a finite speed all frames share?")
ax.legend(fontsize=8, frameon=False, loc="upper left", bbox_to_anchor=(0.0, 0.92))
fig.tight_layout(); fig.savefig("figures/three_planes.png", dpi=150); plt.close(fig)

# ---- 3. the clock: what no time direction rules out ----
fig, ax = plt.subplots(figsize=(6.4, 4.4))
v = np.linspace(-0.98, 0.98, 400)
ax.plot(v, np.sqrt(1 - v*v), color=BLUE, lw=2.4, label="size-one changes: rate = √(1 − v²), the same both ways")
ax.plot(v, 1 + v, color=RED, lw=1.8, ls="--", label="the one-wall family (x + y = 1): rate = 1 + v, lopsided")
ax.plot(v, ((1 + v)/(1 - v))**0.25*np.sqrt(1 - v*v), color=GREY, lw=1.2, ls=":", label="one more lopsided family (a size that leans on one wall)")
ax.set_ylim(0, 2.0); ax.set_xlabel("speed of the moving clock (left is negative)"); ax.set_ylabel("its rate against a resting clock")
ax.set_title("With no time direction only the blue curve is left")
ax.legend(fontsize=8, frameon=False, loc="upper left")
fig.tight_layout(); fig.savefig("figures/clock_rate.png", dpi=150); plt.close(fig)
print("wrote figures/plane_ruler.png, figures/three_planes.png, figures/clock_rate.png")
