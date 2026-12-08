"""Fifth figure for 4.4.29.32.1.3 (round 5): are the two readings forced?

Four placements, one per box of a 2 by 2 table: does the joint group (rows), does the placement keep information
(columns: keeps, loses). Dots are values, squares their placement once, rings their placement twice. Grouping is a ring on its
square (placing twice is placing once, Lean `split_groups_iff`); keeping information is no two dots sharing a square.
Only the identity is in the top-left box, and it alone makes the zero record a zero for meetings (`zero_meets_iff`).
"""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

# rational points on the unit circle, (a + bi)/c with a^2 + b^2 = c^2, and their negatives: Gaussian fractions
pts = [complex(3, 4) / 5, complex(-4, 3) / 5, complex(5, 12) / 13, complex(-8, 15) / 17, 1, 1j, complex(1, 1) / 2 ** 0.5]
pts = pts[:6] + [complex(-3, -4) / 5]
ident = lambda z: z
fifth = lambda z: z ** 5 / abs(z) ** 4
size = lambda t: abs(t)
nrm = lambda z: abs(z) ** 2

fig, ax = plt.subplots(2, 2, figsize=(10.5, 10))
th = np.linspace(0, 2 * np.pi, 200)
cols = plt.cm.tab10(np.arange(len(pts)))


def circle_panel(a, rho, title):
    a.plot(np.cos(th), np.sin(th), color="0.85", lw=1)
    for z, c in zip(pts, cols):
        r1, r2 = rho(z), rho(rho(z))
        a.plot(z.real, z.imag, "o", color=c, ms=7)
        a.plot(r1.real, r1.imag, "s", color=c, ms=13, mfc="none", mew=1.8)
        a.plot(r2.real, r2.imag, "o", color=c, ms=19, mfc="none", mew=1.2)
        if abs(r1 - z) > 1e-9:
            a.annotate("", (r1.real, r1.imag), (z.real, z.imag),
                       arrowprops=dict(arrowstyle="->", color=c, lw=0.8, alpha=0.6))
    a.set_aspect("equal"); a.set_xlim(-1.35, 1.35); a.set_ylim(-1.35, 1.35)
    a.set_title(title, fontsize=11)
    a.set_xticks([]); a.set_yticks([])


circle_panel(ax[0, 0], ident, "Groups and keeps: the value itself\n(the zero record is a zero for meetings)")
circle_panel(ax[1, 0], fifth, "Keeps, doesn't group: z ↦ z⁵/|z|⁴\n(keeps reals, sizes and i)")

a = ax[0, 1]
xs = [-2, -1.5, -1, -0.5, 0.5, 1, 1.5, 2]
a.axhline(0, color="0.85", lw=1)
for k, t in enumerate(xs):
    c = plt.cm.tab10(k % 10)
    a.plot(t, 0, "o", color=c, ms=7)
    a.plot(size(t), 0.6, "s", color=c, ms=13, mfc="none", mew=1.8)
    a.plot(size(size(t)), 0.6, "o", color=c, ms=19, mfc="none", mew=1.2)
    a.annotate("", (size(t), 0.55), (t, 0.05), arrowprops=dict(arrowstyle="->", color=c, lw=0.8, alpha=0.6))
a.set_ylim(-0.6, 1.2); a.set_xlim(-2.4, 2.4); a.set_yticks([])
a.text(-2.3, -0.4, "values (dots)", fontsize=9); a.text(-2.3, 0.95, "placed once and twice", fontsize=9)
a.set_title("Groups, doesn't keep: t ↦ |t|\n(keeps sizes, forgets the sign)", fontsize=11)

pts2 = [1, 1j, -1, complex(1, 1) / 2, complex(3, 4) / 5 * 0.9]
a = ax[1, 1]
a.plot(np.cos(th), np.sin(th), color="0.85", lw=1)
for k, z in enumerate(pts2):
    c = plt.cm.tab10(k)
    r1, r2 = nrm(z), nrm(nrm(z))
    a.plot(z.real, z.imag, "o", color=c, ms=7)
    a.plot(r1, 0, "s", color=c, ms=13, mfc="none", mew=1.8)
    a.plot(r2, 0, "o", color=c, ms=19, mfc="none", mew=1.2)
a.set_aspect("equal"); a.set_xlim(-1.35, 1.35); a.set_ylim(-1.35, 1.35); a.set_xticks([]); a.set_yticks([])
a.set_title("Neither: z ↦ |z|²\n(1, i and −1 share one square; rings slide off)", fontsize=11)

fig.text(0.30, 0.965, "keeps information", ha="center", fontsize=12, weight="bold")
fig.text(0.76, 0.965, "loses information", ha="center", fontsize=12, weight="bold")
fig.text(0.015, 0.73, "groups", rotation=90, va="center", fontsize=12, weight="bold")
fig.text(0.015, 0.27, "doesn't group", rotation=90, va="center", fontsize=12, weight="bold")
fig.suptitle("Dots: values · squares: placed once · rings: placed twice", y=0.995, fontsize=10, color="0.3")
fig.tight_layout(rect=(0.03, 0, 1, 0.96))
fig.savefig("figures/readings.png", dpi=120)
print("wrote figures/readings.png")
