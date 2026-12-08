#!/usr/bin/env python3
"""Pictures for 0.9.1, prime exponents. Our own drawings, matplotlib only. Run from this folder."""
import json, math
from fractions import Fraction as F
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch

SUP = str.maketrans("-0123456789", "⁻⁰¹²³⁴⁵⁶⁷⁸⁹")
def nm(a, b):
    x = F(2) ** a * F(3) ** b
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"

# ---------- 1. the operation as adding arrows, and the cost of the shift
fig, (ax, bx) = plt.subplots(1, 2, figsize=(13, 6.2), gridspec_kw={"width_ratios": [1.15, 1]})
cols = {(0, 0): "#2b7bba", (1, 0): "#e08a1e", (0, 1): "#3a9e4f", (1, 1): "#a04ca0"}
names = {(0, 0): "squares (pull 1, 4, 9 …)", (1, 0): "2 × a square (pull 2, 8 …)",
         (0, 1): "3 × a square (pull 3, 12 …)", (1, 1): "6 × a square (pull 6 …)"}
for a in range(-2, 3):
    for b in range(-2, 3):
        c = cols[(a % 2, b % 2)]
        ax.scatter(a, b, s=900, color=c, alpha=0.18, zorder=1)
        ax.text(a, b, nm(a, b), ha="center", va="center", fontsize=10, zorder=3)
for key, lab in names.items():
    ax.scatter([], [], s=120, color=cols[key], alpha=0.5, label=lab)
def arrow(ax, p, q, color, lw=2.2):
    ax.add_patch(FancyArrowPatch(p, q, arrowstyle="-|>", mutation_scale=18, color=color, lw=lw, zorder=2,
                                 shrinkA=14, shrinkB=14))
arrow(ax, (0, 0), (-1, 1), "#c0392b"); arrow(ax, (-1, 1), (1, 0), "#c0392b"); arrow(ax, (0, 0), (1, 0), "black", 3)
ax.text(-1.05, 1.42, "slope 3/2\narrow (−1, 1)", ha="center", fontsize=9, color="#c0392b")
ax.text(0.15, 1.55, "then slope 4/3\narrow (2, −1)", fontsize=9, color="#c0392b")
ax.text(0.5, -0.38, "a ∘ₖ b: slope 2 = arrow (1, 0)", ha="center", fontsize=9.5, weight="bold")
ax.set_xlabel("exponent of 2", fontsize=11); ax.set_ylabel("exponent of 3", fontsize=11)
ax.set_xticks(range(-2, 3)); ax.set_yticks(range(-2, 3)); ax.set_xlim(-2.6, 2.6); ax.set_ylim(-4.3, 2.6)
ax.set_aspect("equal"); ax.grid(alpha=0.25)
ax.legend(loc="lower left", fontsize=8.5, title="parity class = which pulls connect", title_fontsize=8.5,
          framealpha=0.9)
ax.set_title("Slopes as arrows: composing adds arrows\n(the wall, slope 0, is not on the grid at all)", fontsize=11.5)

bx.axis("off"); bx.set_xlim(0, 10); bx.set_ylim(0, 10)
def box(x, y, w, h, text, fc):
    bx.add_patch(FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.15", fc=fc, ec="#444", lw=1.2))
    bx.text(x + w / 2, y + h / 2, text, ha="center", va="center", fontsize=10.5)
box(0.3, 7.2, 3.3, 1.6, "value a\n3/4 = 2⁻²·3", "#f4f4f4")
box(6.4, 7.2, 3.3, 1.6, "slope 1 + a\n7/4 = 2⁻²·7", "#f4f4f4")
box(6.4, 3.6, 3.3, 1.6, "arrows add\n(no reducing,\nno gcd)", "#dff0d8")
box(0.3, 3.6, 3.3, 1.6, "back to a value:\nsubtract 1,\nfactor again", "#f9e0d9")
bx.add_patch(FancyArrowPatch((3.8, 8.0), (6.2, 8.0), arrowstyle="-|>", mutation_scale=18, color="#c0392b", lw=2.2))
bx.text(5.0, 9.3, "shift by one (hard)", ha="center", fontsize=9.5, color="#c0392b")
bx.text(4.4, 6.0, "3 is gone, 7 is new:\nthe numerator's axes are replaced,\nthe denominator's kept", ha="center", fontsize=9,
        color="#c0392b")
bx.add_patch(FancyArrowPatch((8.05, 7.0), (8.05, 5.4), arrowstyle="-|>", mutation_scale=18, color="#2e7d32", lw=2.2))
bx.text(8.3, 6.2, "compose\n(easy)", fontsize=9.5, color="#2e7d32")
bx.add_patch(FancyArrowPatch((6.2, 4.4), (3.8, 4.4), arrowstyle="-|>", mutation_scale=18, color="#c0392b", lw=2.2))
bx.text(1.0, 1.7, "In exponents the operation itself is plain adding.\nAll of its cost sits in one place: a ↦ 1 + k·a.",
        fontsize=10.5)
bx.set_title("Where the work goes", fontsize=11.5)
fig.tight_layout(); fig.savefig("figures/operation-as-arrows.png", dpi=130); plt.close(fig)

# ---------- 2. three planes: boosts and turns become lattices, drift does not
fig, axs = plt.subplots(1, 3, figsize=(15, 5.2))
ax = axs[0]
t = [i / 50 for i in range(-120, 121)]
ax.plot([math.cosh(x) for x in t], [math.sinh(x) for x in t], color="#999", lw=1)
for a in range(-2, 3):
    for b in range(-1, 2):
        r = 2.0 ** a * 3.0 ** b; g, h = (r + 1 / r) / 2, (r - 1 / r) / 2
        if g > 3.6: continue
        ax.scatter(g, h, s=36, color="#2b7bba", zorder=3)
        ax.annotate(f"({a},{b})", (g, h), textcoords="offset points", xytext=(6, -3), fontsize=8)
ax.set_xlim(0.8, 3.9); ax.set_ylim(-3.2, 3.2); ax.grid(alpha=0.25)
ax.set_xlabel("g (clock part)"); ax.set_ylabel("h (ruler part)")
ax.set_title("Boosts (split plane): Doppler factor r = 2ᵃ3ᵇ\nrapidity is the arrow (a, b); composing adds",
             fontsize=10.5)

ax = axs[1]
th = [i / 100 * 2 * math.pi for i in range(101)]
ax.plot([math.cos(x) for x in th], [math.sin(x) for x in th], color="#999", lw=1)
def tm(x, y): return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def tp(x, n):
    y = (1.0, 0.0); b = x if n >= 0 else (x[0], -x[1])
    for _ in range(abs(n)): y = tm(y, b)
    return y
A5, A13 = (3 / 5, 4 / 5), (5 / 13, 12 / 13)
for m in range(-2, 3):
    for n in range(-1, 2):
        z = tm(tp(A5, m), tp(A13, n))
        ax.scatter(*z, s=34, color="#3a9e4f", zorder=3)
        if n == 0 or m == 0:
            ax.annotate(f"({m},{n})", z, textcoords="offset points", xytext=(5, 3), fontsize=8)
for q in range(4):
    z = tp((0.0, 1.0), q); ax.scatter(*z, s=70, marker="s", color="#a04ca0", zorder=4)
ax.text(0, -1.42, "axes: 5 via 2 + i, 13 via 3 + 2i (one per prime 1 mod 4)\nsquares: quarter turns, from 1 + i (prime 2)\n"
        "primes 3 mod 4 give nothing", ha="center", fontsize=8.5)
ax.set_xlim(-1.3, 1.3); ax.set_ylim(-1.75, 1.3); ax.set_aspect("equal"); ax.grid(alpha=0.25)
ax.set_title("Turns (complex plane): z/z̄ over Gaussian primes\nturn = quarter turn × arrow (m, n)", fontsize=10.5)

ax = axs[2]
ax.axhline(0, color="#999", lw=1)
for b in [F(-3, 2), F(-1, 2), F(0), F(1, 3), F(1, 2), F(1), F(3, 2)]:
    ax.scatter(float(b), 0, s=40, color="#e08a1e", zorder=3)
    ax.annotate(str(b), (float(b), 0), textcoords="offset points", xytext=(-6, 8), fontsize=9)
ax.annotate("", xy=(1.5, -0.35), xytext=(0.5, -0.35), arrowprops=dict(arrowstyle="-|>", color="#c0392b", lw=2))
ax.annotate("", xy=(0.5, -0.35), xytext=(0, -0.35), arrowprops=dict(arrowstyle="-|>", color="#2b7bba", lw=2))
ax.text(0.75, -0.65, "ghost ratios add: 1/2 + 1 = 3/2", ha="center", fontsize=9)
ax.text(0, 0.6, "size: an arrow, as for any fraction\nghost part b/a: plain adding, no lattice", ha="center",
        fontsize=9.5)
ax.set_xlim(-2, 2.2); ax.set_ylim(-1, 1); ax.set_yticks([]); ax.set_xlabel("ghost ratio b/a")
ax.set_title("Drift (dual plane): a + b·ε, ε² = 0\nexponents don't help the ghost", fontsize=10.5)
fig.tight_layout(); fig.savefig("figures/three-planes.png", dpi=130); plt.close(fig)

# ---------- 3. how long the notation gets
st = json.load(open("lengths.json"))
fig, ax = plt.subplots(figsize=(8.5, 4.8))
Ns = ["10", "100", "1000"]; x = range(3)
ax.bar([i - 0.2 for i in x], [st[n]["frac"] for n in Ns], 0.4, label="fraction  (360/7)", color="#2b7bba")
ax.bar([i + 0.2 for i in x], [st[n]["sparse"] for n in Ns], 0.4, label="sparse exponents  (2³·3²·5·7⁻¹)",
       color="#e08a1e")
for i, n in enumerate(Ns):
    ax.text(i - 0.2, st[n]["frac"] + 0.2, f"{st[n]['frac']:.1f}", ha="center", fontsize=9)
    ax.text(i + 0.2, st[n]["sparse"] + 0.2, f"{st[n]['sparse']:.1f}", ha="center", fontsize=9)
ax.set_xticks(list(x)); ax.set_xticklabels([f"p, q ≤ {n}" for n in Ns])
ax.set_ylabel("mean characters"); ax.legend(fontsize=9, loc="upper left")
ax.text(2.45, 3.0, "sparse wins only on\nhigh powers:\n1024 = 2¹⁰, 625 = 5⁴", fontsize=9, ha="right")
ax.set_title("Verbosity: sparse exponents run about twice as long as the fraction", fontsize=11)
fig.tight_layout(); fig.savefig("figures/notation-length.png", dpi=130); plt.close(fig)
print("wrote figures/operation-as-arrows.png, figures/three-planes.png, figures/notation-length.png")
