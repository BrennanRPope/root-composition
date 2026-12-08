#!/usr/bin/env python3
"""Pictures for 7.2.12, Chebyshev's real zeros seen from the circle. Our own drawings, matplotlib only."""
import math, os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

BLUE, ORANGE, GREEN, RED, GREY = "#2b7bba", "#e08a1e", "#3a9e4f", "#c0392b", "#888888"
os.makedirs("figures", exist_ok=True)
t = np.linspace(0, 2 * math.pi, 400)
xs = np.linspace(-1, 1, 600)

def T(n, x): return np.cos(n * np.arccos(np.clip(x, -1, 1)))

# ---------- 1. the zeros live on the circle; their shadows are the real zeros
n = 5
fig, (ax, bx) = plt.subplots(2, 1, figsize=(7, 9), sharex=True, gridspec_kw={"height_ratios": [1.15, 1]})
ax.plot(np.cos(t), np.sin(t), color=GREY, lw=1)
ax.axhline(0, color="black", lw=0.8)
for j in range(2 * n):
    a = math.pi * (2 * j + 1) / (2 * n)
    zx, zy = math.cos(a), math.sin(a)
    ax.plot([zx, zx], [zy, 0], color=BLUE, lw=0.8, ls="--")
    ax.plot(zx, zy, "o", color=RED, ms=7)
for j in range(n):
    ax.plot(math.cos(math.pi * (2 * j + 1) / (2 * n)), 0, "o", color=BLUE, ms=8)
ax.text(0, 1.18, "the 10 points with z¹⁰ = −1 (red) sit on the unit circle", ha="center", fontsize=10.5)
ax.text(0, -1.28, "drop each straight down: mirror pairs land together,\nso 10 points give 5 shadows (blue)",
        ha="center", fontsize=10)
ax.set_aspect("equal"); ax.set_ylim(-1.5, 1.35); ax.axis("off")
ax.set_title("T₅ seen from the circle", fontsize=12)

bx.plot(xs, T(n, xs), color=BLUE, lw=2)
bx.axhline(0, color="black", lw=0.8)
for j in range(n):
    r = math.cos(math.pi * (2 * j + 1) / (2 * n))
    bx.plot(r, 0, "o", color=BLUE, ms=8)
    bx.axvline(r, color=BLUE, lw=0.6, ls="--")
bx.set_ylim(-1.3, 1.3); bx.set_xlim(-1.25, 1.25)
bx.set_xlabel("x"); bx.set_ylabel("T₅(x)")
bx.text(0, -1.22, "the shadows are exactly where T₅ crosses zero: five real zeros, all inside (−1, 1)",
        ha="center", fontsize=9.5)
fig.tight_layout(); fig.savefig("figures/1-zeros-from-the-circle.png", dpi=130); plt.close(fig)

# ---------- 2. composing is turning: T₂ ∘ T₃ = T₆ because the angle is multiplied
fig, ax = plt.subplots(figsize=(7.2, 7))
ax.plot(np.cos(t), np.sin(t), color=GREY, lw=1)
ax.axhline(0, color="black", lw=0.8)
th = 0.33
pts = [(th, "z", BLUE), (3 * th, "z³", ORANGE), (6 * th, "(z³)² = z⁶", GREEN)]
for a, lab, col in pts:
    zx, zy = math.cos(a), math.sin(a)
    ax.plot([0, zx], [0, zy], color=col, lw=1.6)
    ax.plot(zx, zy, "o", color=col, ms=8)
    ax.plot([zx, zx], [zy, 0], color=col, lw=0.8, ls="--")
    ax.plot(zx, 0, "s", color=col, ms=6)
    ax.text(1.12 * zx, 1.12 * zy, lab, color=col, ha="center", va="center", fontsize=11)
ax.text(0, -1.25, "Compose z with itself 3 times: the angle triples. Then twice more: it doubles.\n"
        "Seen from the side (squares), x goes to T₃(x), then to T₂(T₃(x)) = T₆(x).",
        ha="center", fontsize=10)
ax.set_aspect("equal"); ax.set_xlim(-1.35, 1.35); ax.set_ylim(-1.45, 1.3); ax.axis("off")
ax.set_title("Tₘ ∘ Tₙ = Tₘₙ: powers multiply, so the side views compose", fontsize=12)
fig.tight_layout(); fig.savefig("figures/2-composing-is-turning.png", dpi=130); plt.close(fig)

# ---------- 3. levels: inside the band every solution is real, outside most are not
n = 4
fig, (ax, bx) = plt.subplots(1, 2, figsize=(12, 5))
xw = np.linspace(-1.12, 1.12, 800)
Tw = np.polynomial.chebyshev.chebval(xw, [0] * n + [1])
ax.plot(xw, Tw, color=BLUE, lw=2)
ax.axhspan(-1, 1, color=GREEN, alpha=0.08)
for c, col in [(0.6, GREEN), (1.6, RED)]:
    ax.axhline(c, color=col, lw=1.2)
    p = np.zeros(n + 1); p[n] = 1
    coef = np.polynomial.chebyshev.cheb2poly(p); coef[0] -= c
    r = np.roots(coef[::-1])
    real = r[np.abs(r.imag) < 1e-9].real
    ax.plot(real, [c] * len(real), "o", color=col, ms=7)
    ax.text(1.32, c + 0.07, f"c = {c}: {len(real)} real", color=col, va="bottom", fontsize=10)
ax.set_ylim(-1.4, 2.2); ax.set_xlim(-1.3, 2.1)
ax.set_xlabel("x"); ax.set_ylabel("T₄(x)")
ax.set_title("T₄(x) = c: inside the band (green) all 4 are real;\noutside, only 2", fontsize=11)

bx.plot(np.cos(t), np.sin(t), color=GREY, lw=1)
bx.axhline(0, color="black", lw=0.8)
c = 0.6
a = math.acos(c)
for s in (1, -1):
    bx.plot(math.cos(s * a), math.sin(s * a), "o", color=GREEN, ms=8)
c2 = 1.6
w1, w2 = c2 + math.sqrt(c2 ** 2 - 1), c2 - math.sqrt(c2 ** 2 - 1)
for w in (w1, w2):
    bx.plot(w, 0, "o", color=RED, ms=8)
bx.text(0, 1.2, "zⁿ = w with w + 1/w = 2c", ha="center", fontsize=10.5)
bx.text(math.cos(a) + 0.08, math.sin(a) + 0.05, "c = 0.6: w on the circle", color=GREEN, fontsize=10)
bx.text(1.2, -0.25, "c = 1.6: w off it", color=RED, fontsize=10)
bx.text(0.2, -1.3, "w on the circle ⇒ every z on the circle ⇒ every shadow real.\n"
        "w off the circle ⇒ only the z's on the real line give real shadows.", ha="center", fontsize=9.5)
bx.set_aspect("equal"); bx.set_xlim(-1.4, 3.3); bx.set_ylim(-1.55, 1.35); bx.axis("off")
bx.set_title("The circle says whether there are real zeros", fontsize=11)
fig.tight_layout(); fig.savefig("figures/3-levels-inside-and-outside.png", dpi=130); plt.close(fig)
print("wrote figures/1-zeros-from-the-circle.png, figures/2-composing-is-turning.png, figures/3-levels-inside-and-outside.png")
