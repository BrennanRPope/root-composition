"""Figure for 4.4.31: one chain composed across the elliptic-to-hyperbolic line."""
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import mpmath as mp

BLUE, ORANGE, GREY, MAG = "#1f77b4", "#e6550d", "#888888", "#b5179e"
here = pathlib.Path(__file__).resolve().parent


def chain(t0, t1, h, re, im):
    """The chain's own step with k = 0 and d(t) = -t: re' = re - d h im, im' = im + h re."""
    ts, R, I = [t0], [re], [im]
    t = t0
    while t < t1:
        d = -t
        re, im = re - d*h*im, im + h*re
        t += h
        ts.append(t); R.append(re); I.append(im)
    return np.array(ts), np.array(R), np.array(I)


fig, ax = plt.subplots(1, 3, figsize=(15, 4.6))

# (a) the dial plane
kk = np.linspace(-2.2, 2.2, 400)
a0 = ax[0]
a0.fill_between(kk, kk**2/4, 1.6, color=BLUE, alpha=0.12)
a0.fill_between(kk, -1.6, kk**2/4, color=ORANGE, alpha=0.12)
a0.plot(kk, kk**2/4, color="k", lw=1.5)
a0.annotate("", xy=(0, -1.3), xytext=(0, 1.3), arrowprops=dict(arrowstyle="->", color=MAG, lw=2.5))
a0.text(0.08, 1.15, "the chain:\nd slides down,\nk = 0", color=MAG, fontsize=10, va="top")
a0.text(-2.0, 1.35, "elliptic turns  (Δ < 0)\nphase winds", color=BLUE, fontsize=10, va="top")
a0.text(-2.0, -1.0, "hyperbolic turns  (Δ > 0)\ngrowth / decay", color=ORANGE, fontsize=10)
a0.text(0.75, -0.35, "parabolic turns\nΔ = k² − 4d = 0", fontsize=9, rotation=0)
a0.set_xlim(-2.2, 2.2); a0.set_ylim(-1.6, 1.6)
a0.set_xlabel("trace dial k"); a0.set_ylabel("determinant dial d")
a0.set_title("(a) where the chain goes on the (k, d) plane", fontsize=11)

# (b) the pair along the chain, against Airy's two solutions
h = 0.001
T0, T1 = -12.0, 2.6
for start, col, lab, f in ((mp.airyai, BLUE, "chain started on Ai", mp.airyai), (mp.airybi, GREY, "chain started on Bi", mp.airybi)):
    ts, R, I = chain(T0, T1, h, float(start(T0, derivative=1)), float(start(T0)))
    ax[1].plot(ts, I, color=col, lw=1.8, label=lab)
    tt = np.linspace(T0, T1, 300)
    ax[1].plot(tt, [float(f(t)) for t in tt], color="k", lw=0.7, ls="--")
ax[1].axvline(0, color="k", lw=1)
ax[1].axvspan(T0, 0, color=BLUE, alpha=0.07); ax[1].axvspan(0, T1, color=ORANGE, alpha=0.07)
ax[1].set_ylim(-0.6, 1.6); ax[1].set_xlim(T0, T1)
ax[1].text(-11.5, 1.35, "elliptic side: the pair oscillates\n(a phase that winds)", color=BLUE, fontsize=9)
ax[1].text(-0.15, 1.15, "hyperbolic side →\none grows, one decays", color=ORANGE, fontsize=9, ha="right")
ax[1].set_xlabel("position along the chain t   (dial d = −t)")
ax[1].set_ylabel("im part of the state")
ax[1].legend(loc="lower left", fontsize=8, frameon=False)
ax[1].set_title("(b) the chain is Airy's equation; dashed = Ai, Bi", fontsize=11)

# (c) the state's path in the (re, im) plane: winds while turning, runs straight out along the light cone once boosting
ts, R, I = chain(-12.0, 2.0, h, 0.35, 0.25)
s = np.arcsinh(4*R)/4, np.arcsinh(4*I)/4   # asinh scale so the small turns and the large run both fit
turn = ts <= 0
ax[2].plot(s[0][turn], s[1][turn], color=BLUE, lw=1.4, label="elliptic side: winds round")
ax[2].plot(s[0][~turn], s[1][~turn], color=ORANGE, lw=2.2, label="hyperbolic side: straight out")
ax[2].plot(0, 0, "k+", ms=8)
ax[2].set_aspect("equal"); ax[2].set_xlim(-1.3, 1.3); ax[2].set_ylim(-1.3, 1.3)
ax[2].set_xlabel("re (asinh scale)"); ax[2].set_ylabel("im (asinh scale)")
ax[2].legend(loc="lower right", fontsize=8, frameon=False)
ax[2].set_title("(c) the state: winds, then runs straight out", fontsize=11)

fig.tight_layout()
save_small(fig, here / "figures" / "sc1_chain_across_the_line.png", dpi=110, bbox_inches="tight")
print("wrote figures/sc1_chain_across_the_line.png")
