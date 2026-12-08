#!/usr/bin/env python3
"""Pictures for 0.4.4.5 (our own drawings, matplotlib only)."""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

# 1. The knob: the unit shell |a|^2 - s|b|^2 = 1 as the dial s on the new half's square moves.
fig, axs = plt.subplots(1, 3, figsize=(12, 4.8))
th = np.linspace(0, 2 * np.pi, 400)
for ax, s, title in zip(axs, (-1.0, 0.0, 1.0),
                        ("s < 0: a sphere (bounded)\nno channel: the new half stays",
                         "s = 0: a cylinder (a whole line)\none channel: the new half is a ghost, read away",
                         "s > 0: a hyperboloid (unbounded)\nsplit side: zero divisors, still no channel past step one")):
    if s < 0:
        ax.plot(np.cos(th), np.sin(th) / np.sqrt(-s), color="C0", lw=2)
    elif s == 0:
        for a0 in (-1, 1):
            ax.plot([a0, a0], [-2.4, 2.4], color="C1", lw=2)
    else:
        u = np.linspace(-1.6, 1.6, 200)
        for sg in (-1, 1):
            ax.plot(sg * np.cosh(u), np.sinh(u) / np.sqrt(s), color="C3", lw=2)
        ax.plot([-2.4, 2.4], [-2.4, 2.4], ls=":", color="gray"); ax.plot([-2.4, 2.4], [2.4, -2.4], ls=":", color="gray")
        ax.text(1.5, 2.15, "size 0", color="gray", fontsize=8)
    ax.set_xlim(-2.5, 2.5); ax.set_ylim(-2.5, 2.5); ax.set_aspect("equal")
    ax.axhline(0, color="k", lw=0.4); ax.axvline(0, color="k", lw=0.4)
    ax.set_xlabel("old part |a|"); ax.set_ylabel("new half |b|")
    ax.set_title(title, fontsize=9)
fig.suptitle("One knob: the square of the new half (l^2 = s) decides whether a dimension can be lost", fontsize=11)
fig.tight_layout(rect=[0, 0, 1, 0.93]); fig.savefig("figures/the_knob.png", dpi=130); plt.close(fig)

# 2. The tick: lambda^2 = t lambda - 1, t = 2 - w. Where can the turning dimension be read away?
fig, ax = plt.subplots(figsize=(9, 4.2))
w = np.linspace(-2.5, 8.5, 600); t = 2 - w
ax.axvspan(0, 4, color="C0", alpha=0.12)
ax.text(2, 3.2, "the tick turns (|t| <= 2)\nno fraction channel inside", ha="center", fontsize=9, color="C0")
ax.plot(w, t, color="k", lw=1)
rs = [r for r in (2, 3, 4, 3 / 2, 5 / 2, -2, -3, -3 / 2, -4, -5 / 2)]
for r in rs:
    tt = r + 1 / r
    if -6.5 < tt < 4.6 and abs(tt + 6) > 0.3:
        ax.plot(2 - tt, tt, "o", color="C3", ms=5)
ax.plot([0], [2], "s", color="C1", ms=9); ax.annotate("no pull: t = 2\nthe step is a ghost", (0, 2), (-2.4, -1.2),
                                                      fontsize=8, arrowprops=dict(arrowstyle="->"))
ax.plot([4], [-2], "s", color="C1", ms=9); ax.annotate("wall mode: t = -2\n(strength 1 at q = pi)", (4, -2), (4.4, 0.6),
                                                       fontsize=8, arrowprops=dict(arrowstyle="->"))
ax.plot([8], [-6], "D", color="C2", ms=7)
ax.annotate("strength 2 at the wall: t = -6\nthe root-2 field, no channel", (8, -6), (4.2, -6.2), fontsize=8,
            arrowprops=dict(arrowstyle="->"))
ax.text(-2.4, 4.0, "red: t = r + 1/r, the turn splits\ninto growth r^n and decay r^-n", fontsize=8, color="C3")
ax.set_xlabel("pull w"); ax.set_ylabel("tick trace t = 2 - w"); ax.set_xlim(-2.6, 8.6); ax.set_ylim(-6.8, 4.8)
ax.set_title("The tick keeps its turning dimension while the pull is on; it can be read away only at the edges",
             fontsize=10)
fig.tight_layout(); fig.savefig("figures/tick_channels.png", dpi=130); plt.close(fig)

# 3. Averages: independent unit grains fade like a half-life; correlated ones keep their size.
fig, ax = plt.subplots(figsize=(8, 3.8))
n = np.arange(0, 21); c, s_ = 3 / 5, 4 / 5; th0 = np.arctan2(s_, c)
ax.plot(n, c ** n, "o-", color="C0", label="independent grains: average = (3/5)^n (a half-life)")
ax.plot(n, np.cos(n * th0), "s--", color="C3", ms=4, label="the same grains turning together: cos(n theta)")
ax.axhline(0, color="k", lw=0.4)
ax.set_xlabel("number of grains n (each a pure turn, size 1)"); ax.set_ylabel("plain part of the aggregate")
ax.set_title("No grain loses anything; the average of independent ones still fades", fontsize=10)
ax.legend(fontsize=8, loc="lower right")
fig.tight_layout(); fig.savefig("figures/averages_fade.png", dpi=130); plt.close(fig)
print("wrote figures/the_knob.png, figures/tick_channels.png, figures/averages_fade.png")
