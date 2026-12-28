"""Left: the arrows of all places for one event, end to end. Right: a crowd of arrows with a middle, thrown up like a ball; its middle keeps the tick."""
import os, sys, numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.append(os.path.join(HERE, *[os.pardir] * 4, "tools"))
from figure_save import save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

blue, orange, ink, soft = "#1f6fc4", "#d9620f", "#1c1c1c", "#9a9a9a"
plt.rcParams.update({"font.size": 12, "font.family": "DejaVu Sans"})
fig, (l, r) = plt.subplots(1, 2, figsize=(13.6, 7.6), gridspec_kw={"width_ratios": [1, 1.25]})
M = 256; h = np.arange(-60, 61); a = np.exp(2j * np.pi * h * h / M) * np.exp(-(h / 52) ** 6); ends = np.concatenate([[0], np.cumsum(a)])
def arrow(ax, p, q, **k): ax.annotate("", q, p, arrowprops=dict(arrowstyle="-|>", shrinkA=0, shrinkB=0, **k))
for k, (p, q) in enumerate(zip(ends, ends[1:])):
    n = abs(h[k]) <= 8; arrow(l, (p.real, p.imag), (q.real, q.imag), mutation_scale=7, lw=2.2 if n else .9, color=orange if n else soft)
arrow(l, (0, 0), (ends[-1].real, ends[-1].imag), mutation_scale=18, lw=2.4, color=blue)
l.plot(ends.real, ends.imag, alpha=0); l.set_aspect("equal"); l.margins(.08); l.axis("off")
l.set_title("Most arrows go round in rings", loc="left", fontsize=15, color=ink)
l.text(0, -.02, "One arrow for each place the path could go through, end to end.\nOrange: the 17 places nearest the balanced one, all\nwithin a quarter turn.\nBlue: what all of them come to.", transform=l.transAxes, va="top", color="#444")
xs = [0, 6, 9, 9, 6, 0]; X = np.arange(-40, 40, .05); k = .35; w0 = 2.1
base = np.exp(-(X / w0) ** 2 / 2).astype(complex); fr = 2 * np.pi * np.fft.fftfreq(len(X), .05)
for t, x in enumerate(xs):
    psi = np.fft.ifft(np.exp(-1j * fr ** 2 * t / (4 * k)) * np.fft.fft(base)); c = 2.6 * t
    for d in np.arange(-9, 9.1, .75):
        z = 1.5 * (np.interp(d, X, psi.real) + 1j * np.interp(d, X, psi.imag))
        if abs(z) > .08: arrow(r, (c, x + d), (c + z.real, x + d + z.imag), mutation_scale=9, lw=1.4, color=orange if abs(d) < 1.6 else soft)
    r.text(c, -10.6, f"tick {t}", ha="center", color="#444")
r.plot([2.6 * t for t in range(6)], xs, "o-", color=blue, ms=9, lw=1.6, zorder=5)
r.set_xlim(-1.4, 15); r.set_ylim(-11.4, 18.5); r.axis("off")
r.set_title("The middle of a crowd keeps the tick", loc="left", fontsize=15, color=ink)
r.text(0, -.02, "Thrown up like a ball, against a steady pull. The crowd spreads, but its\nmiddle is at 0, 6, 9, 9, 6, 0: the whole-number tick, exactly.\n(Arrows as seen by someone who rides along with the middle.)", transform=r.transAxes, va="top", color="#444")
fig.subplots_adjust(left=.03, right=.98, top=.93, bottom=.15, wspace=.05)
save_small(fig, os.path.join(HERE, "figures", "mc1_middle.png"), dpi=110)
