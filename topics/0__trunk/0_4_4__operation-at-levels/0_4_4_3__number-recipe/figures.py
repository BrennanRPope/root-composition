#!/usr/bin/env python3
"""Pictures for 0.4.4.3, the number recipe (our own drawings, matplotlib only; every number computed here)."""
import itertools
from fractions import Fraction as F
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

INK, MUTED, GRID = "#0b0b0b", "#5c5c5c", "#e7e7e7"
BUILT, CITED, BOUND, OUT = "#0aac23", "#fbb315", "#dc3c3d", "#9a9a9a"
plt.rcParams.update({"font.size": 10, "axes.edgecolor": "#c2c2c2", "axes.labelcolor": INK,
                     "xtick.color": MUTED, "ytick.color": MUTED, "axes.spines.top": False,
                     "axes.spines.right": False})

# ---------- 1. The landscape map ----------
STAT = {"built": (BUILT, "✓ built by the recipe, proved in Lean"),
        "cited": (CITED, "~ reached, but leaning on a cited theorem (unproven here)"),
        "bound": (BOUND, "✗ the operation can't build it: the table fails to group (bound)"),
        "out":   (OUT,   "– outside the three moves")}
cols = ["1", "2", "4", "8", "16", "any size"]
rows = [("start", [(0, "fractions ℚ", "built")]),
        ("one new unit\nu² = p·u + q", [(1, "complex  Δ<0\ndual  Δ=0\nsplit  Δ a square", "built"),
                                       (1.0, None, None)]),
        ("…its fourth case\nover fractions", [(1, "ℚ(√d)  Δ>0,\nnot a square:\na field, no wall", "built")]),
        ("grade-flip step\n(Clifford)", [(2, "quaternions\n= cl [−1,−1]", "built"), (3, "Cl(3), Cl(2,1),\nCl(1,1,0) …", "built"),
                                        (4, "Cl(3,1) …\nfour-part join", "built"),
                                        (5, "every Cl(p,q,r):\nevery sign, zeros\nallowed", "built")]),
        ("…as matrices\n(Bott)", [(5, "R, C, H blocks,\nperiod 8 (cited,\nchecked to 5 units)", "cited")]),
        ("conjugation step\n(Cayley–Dickson)", [(1, "complex", "built"), (2, "quaternions", "built"),
                                               (3, "octonions\n(grouping fails)", "bound"), (4, "sedenions\n(and zero\ndivisors)", "bound")]),
        ("tables that\ndon't group", [(5, "Lie, Jordan,\nany ungrouped\ntable", "bound")]),
        ("completion by\na distance", [(0, "reals\n(ordinary)", "cited"), (1, "p-adics\n(wall leaves\nthe integers)", "cited"),
                                      (5, "only these two\n(Ostrowski, cited)", "cited")]),
        ("outside the\nthree moves", [(0, "tropical\n(the dial's\ncold limit)", "out"), (1, "surreal", "out")])]
fig, ax = plt.subplots(figsize=(11.5, 9.2)); ax.set_xlim(-1.75, 6); ax.set_ylim(len(rows) + 0.45, -1.1); ax.axis("off")
for j, c in enumerate(cols):
    ax.text(j + 0.5, -0.75, c, ha="center", va="center", fontsize=11, weight="bold", color=INK)
ax.text(2.9, -1.05, "number of units (size over the fractions)", ha="center", fontsize=9.5, color=MUTED)
for i, (lab, cells) in enumerate(rows):
    ax.text(-0.1, i, lab, ha="right", va="center", fontsize=9.5, color=INK)
    ax.plot([-1.7, 6], [i - 0.5, i - 0.5], color=GRID, lw=0.8, zorder=0)
    for (j, txt, st) in cells:
        if txt is None: continue
        col = STAT[st][0]; mark = STAT[st][1][0]
        ax.add_patch(plt.Rectangle((j + 0.04, i - 0.44), 0.92, 0.88, fc=col, alpha=0.18, ec=col, lw=1.6))
        ax.text(j + 0.09, i - 0.38, mark, ha="left", va="top", fontsize=11, weight="bold", color=INK)
        ax.text(j + 0.53, i + 0.03, txt, ha="center", va="center", fontsize=8.3, color=INK)
for k, (st, (col, lab)) in enumerate(STAT.items()):
    y = len(rows) - 0.05 + 0.42 * (k // 2)
    x = -1.6 + (k % 2) * 3.9
    ax.add_patch(plt.Rectangle((x, y - 0.17), 0.22, 0.34, fc=col, alpha=0.35, ec=col))
    ax.text(x + 0.3, y, lab, va="center", fontsize=8.5, color=INK)
fig.suptitle("Every number system the recipe reaches, laid out by the choices that make it\n"
             "(the operation keeps exactly the tables that group)", fontsize=12, color=INK, x=0.02, ha="left")
fig.tight_layout(rect=(0, 0, 1, 0.95)); fig.savefig("figures/landscape.png", dpi=130); plt.close(fig)

# ---------- 2. The wall over fractions: u^2 = q, the cone x^2 = q y^2 ----------
fig, axs = plt.subplots(1, 4, figsize=(12.5, 3.5), sharey=True)
pts = [(F(a, b), F(c, d)) for a in range(-6, 7) for b in (1, 2, 3) for c in range(-6, 7) for d in (1, 2, 3)]
pts = sorted(set(pts))
for ax, q in zip(axs, (-1, 0, 1, 2)):
    xs = [float(x) for x, y in pts]; ys = [float(y) for x, y in pts]
    ax.scatter(xs, ys, s=4, color="#c2c2c2", zorder=1)
    on = [(float(x), float(y)) for x, y in pts if x * x - q * y * y == 0 and (x, y) != (0, 0)]
    t = np.linspace(-2.2, 2.2, 50)
    if q == 0:
        ax.plot([0, 0], [-2.2, 2.2], color=INK, lw=2)
    elif q > 0:
        for sgn in (1, -1): ax.plot(sgn * np.sqrt(q) * t, t, color=INK, lw=2)
    if on: ax.scatter(*zip(*on), s=26, color=BOUND, zorder=3, label="fraction values on the wall")
    if q == 2:
        pell = [(3, 2), (17, 12), (99, 70)]
        for (x, y) in pell:
            ax.scatter([x / y], [1], s=30, color=BUILT, zorder=4)
        ax.annotate("3/2, 17/12, 99/70 …\nslope² − 2 = 1/y²:\nclose in, never land", xy=(99 / 70, 1), xytext=(-2.1, 1.55),
                    fontsize=8, color=INK, arrowprops=dict(arrowstyle="->", color=MUTED))
    name = {-1: "q = −1: complex\nno wall at all", 0: "q = 0: dual\nwall is a line",
            1: "q = 1: split (Δ = 4, a square)\nwall full of fractions",
            2: "q = 2: Δ = 8, not a square\nwall holds no fraction"}[q]
    ax.set_title(name, fontsize=9.5, color=INK); ax.set_xlim(-2.2, 2.2); ax.set_ylim(-2.2, 2.2)
    ax.set_aspect("equal"); ax.set_xlabel("x"); ax.grid(color=GRID, lw=0.6)
axs[0].set_ylabel("y")
axs[2].legend(loc="lower right", fontsize=7.5, frameon=False)
fig.suptitle("Values x + y·u over fractions (grey) and the zero-divisor wall x² = q·y² (black): the fourth case is the last panel",
             fontsize=10.5, color=INK)
fig.tight_layout(rect=(0, 0, 1, 0.93)); fig.savefig("figures/wall_over_fractions.png", dpi=130); plt.close(fig)

# ---------- 3. Two twists, size by size: share of basis triples that group ----------
def neg(a, l): return -a if l == 0 else (neg(a[0], l - 1), neg(a[1], l - 1))
def add(a, b, l): return a + b if l == 0 else (add(a[0], b[0], l - 1), add(a[1], b[1], l - 1))
def zero(l): return F(0) if l == 0 else (zero(l - 1), zero(l - 1))
def basis(l):
    if l == 0: return [F(1)]
    s = basis(l - 1); z = zero(l - 1)
    return [(b, z) for b in s] + [(z, b) for b in s]
def fl(a, l): return a if l == 0 else (fl(a[0], l - 1), neg(fl(a[1], l - 1), l - 1))
def conj(a, l): return a if l == 0 else (conj(a[0], l - 1), neg(a[1], l - 1))
def flip_mul(a, b, l):  # every new unit squares to -1
    if l == 0: return a * b
    (x, y), (x2, y2) = a, b
    return (add(flip_mul(x, x2, l - 1), neg(flip_mul(y, fl(y2, l - 1), l - 1), l - 1), l - 1),
            add(flip_mul(x, y2, l - 1), flip_mul(y, fl(x2, l - 1), l - 1), l - 1))
def cd_mul(a, b, l):
    if l == 0: return a * b
    (x, y), (x2, y2) = a, b
    return (add(cd_mul(x, x2, l - 1), neg(cd_mul(conj(y2, l - 1), y, l - 1), l - 1), l - 1),
            add(cd_mul(y2, x, l - 1), cd_mul(y, conj(x2, l - 1), l - 1), l - 1))
sizes, share_flip, share_cd = [], [], []
for l in range(1, 5):
    B = basis(l); tot = len(B) ** 3
    gf = sum(flip_mul(flip_mul(a, b, l), c, l) == flip_mul(a, flip_mul(b, c, l), l) for a in B for b in B for c in B)
    gc = sum(cd_mul(cd_mul(a, b, l), c, l) == cd_mul(a, cd_mul(b, c, l), l) for a in B for b in B for c in B)
    sizes.append(2 ** l); share_flip.append(100 * gf / tot); share_cd.append(100 * gc / tot)
fig, ax = plt.subplots(figsize=(6.6, 4.0))
xs = np.arange(len(sizes)); w = 0.36
b1 = ax.bar(xs - w / 2 - 0.01, share_flip, w, color=BUILT, label="grade-flip step (Clifford)")
b2 = ax.bar(xs + w / 2 + 0.01, share_cd, w, color="#6b6b6b", label="conjugation step (Cayley–Dickson)")
for rect, v in zip(list(b1) + list(b2), share_flip + share_cd):
    ax.text(rect.get_x() + rect.get_width() / 2, v + 1.5, "%.0f%%" % v if v < 99.95 else "100%", ha="center", fontsize=8.5, color=INK)
ax.set_xticks(xs); ax.set_xticklabels(["%d units\n%s" % (s, n) for s, n in zip(sizes, ["complex", "quaternions", "octonions", "sedenions"])])
ax.set_ylabel("basis triples (ab)c = a(bc), %"); ax.set_ylim(0, 125); ax.set_yticks([0, 20, 40, 60, 80, 100]); ax.grid(axis="y", color=GRID, lw=0.6)
ax.legend(frameon=False, fontsize=8.5, loc="upper center", ncol=2)
ax.set_title("Two ways to add a unit, every square −1: one keeps grouping at every size", fontsize=10.5, color=INK, loc="left")
fig.tight_layout(); fig.savefig("figures/two_steps.png", dpi=130); plt.close(fig)
print("grouping shares, grade flip:", share_flip, " conjugation:", ["%.2f" % s for s in share_cd])

# ---------- 4. Completion: the undo of a at dial p, truncated at m steps ----------
def geo(x, n):
    g = 0
    for _ in range(n): g = 1 - x * g
    return g
p, a = 3, 1
ms = list(range(1, 9))
rem = [a + (-a * geo(p * a, m)) + p * a * (-a * geo(p * a, m)) for m in ms]
ordin = [abs(r) for r in rem]
def val(n):
    v = 0
    while n % p == 0: n //= p; v += 1
    return v
padic = [float(p) ** (-val(r)) for r in rem]
fig, ax = plt.subplots(figsize=(6.6, 4.0))
ax.semilogy(ms, ordin, "-o", color=BOUND, lw=2, ms=6, label="ordinary size: the series runs away")
ax.semilogy(ms, padic, "-s", color=BUILT, lw=2, ms=6, label="3-adic size: the series closes in")
ax.text(8.15, ordin[-1], "3^m", va="center", fontsize=9, color=INK); ax.text(8.15, padic[-1], "3^−m", va="center", fontsize=9, color=INK)
ax.set_xlabel("steps m of the undo  b = −a(1 − 3a + (3a)² − …)"); ax.set_ylabel("size of a ∘₃ b  (should be 0)")
ax.set_xlim(0.6, 8.9); ax.grid(color=GRID, lw=0.6); ax.legend(frameon=False, fontsize=8.5, loc="center left")
ax.set_title("At dial 3 the undo of 1 (that is −1/4) is a limit of integers in the 3-adic size only", fontsize=10.5, color=INK, loc="left")
fig.tight_layout(); fig.savefig("figures/completion.png", dpi=130); plt.close(fig)
