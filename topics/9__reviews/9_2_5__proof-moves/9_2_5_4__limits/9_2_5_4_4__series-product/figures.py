"""Pictures for 9.2.5.4.4, the series product. Run: python3 figures.py (needs matplotlib).

series_product.png, drawn from the Lean definitions with exact fractions:
  left: the M × M square of products aⁱ/i! · bʲ/j! for M = 8. Each diagonal i + j = s (one colour band) adds up to
  (a + b)ˢ/s!, so the triangle i + j < M is the first M terms of exp (a + b). The corner i + j ≥ M (red) is what
  the product of partial sums has over exp (a + b)'s partial sum.
  right: for a = 1, b = −1 (so exp a · exp b should be exp 0 = 1), the gap between the product of partial sums and
  exp 0's partial sum (= 1), and the bound Lean proves for it, 2 · (|a| + |b|)ᴹ/M!, past the start M = 6.
"""
from fractions import Fraction as F
from pathlib import Path
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
OUT.mkdir(exist_ok=True)
GOLD, RED, BLUE, GREY = "#c99a06", "#c0392b", "#2e6fbd", "#9aa0a6"


def exp_term(x, k):
    return F(x) ** k / math.factorial(k)


def exp_sum(x, m):
    return sum(exp_term(x, k) for k in range(m))


def exp_start(x):
    return math.ceil(2 * F(x)) + 2


def main():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11, 4.8))
    M = 8
    a, b = F(1), F(-1)
    for i in range(M):
        for j in range(M):
            inside = i + j < M
            shade = 0.35 + 0.6 * (i + j) / (2 * M)
            col = BLUE if inside else RED
            ax1.add_patch(plt.Rectangle((j, i), 0.95, 0.95, color=col, alpha=shade if inside else 0.75))
    p, q = F(1), F(1, 2)  # a sample pair for the diagonal check
    for s in range(M):
        d = sum(exp_term(p, i) * exp_term(q, s - i) for i in range(s + 1))
        print(f"a = 1, b = 1/2, diagonal {s}: sum over i + j = {s} is {d}; (a + b)^{s}/{s}! = {exp_term(p + q, s)}; equal: {d == exp_term(p + q, s)}")
    ax1.set_xlim(0, M); ax1.set_ylim(0, M); ax1.set_aspect("equal")
    ax1.set_xticks([k + 0.47 for k in range(M)], [str(k) for k in range(M)])
    ax1.set_yticks([k + 0.47 for k in range(M)], [str(k) for k in range(M)])
    ax1.set_xlabel("j (term of exp b)"); ax1.set_ylabel("i (term of exp a)")
    ax1.set_title("Partial sums multiplied: an 8 × 8 square.\nBlue triangle = first 8 terms of exp (a + b); red = corner")

    Ms = list(range(2, 21))
    gaps, bounds = [], []
    c = abs(a) + abs(b)
    for m in Ms:
        gap = abs(exp_sum(a, m) * exp_sum(b, m) - exp_sum(a + b, m))
        bound = 2 * exp_term(c, m)
        gaps.append(float(gap)); bounds.append(float(bound))
        mark = "" if m < exp_start(c) else ("  within bound" if gap <= bound else "  OVER BOUND")
        print(f"M = {m:2d}: gap {float(gap):.3e}  bound 2·2^M/M! {float(bound):.3e}{mark}")
    ax2.semilogy(Ms, gaps, "o-", color=BLUE, label="gap: (partial sum of e¹)(partial sum of e⁻¹) − 1")
    ax2.semilogy(Ms, bounds, "s--", color=GOLD, label="bound proved in Lean: 2 · 2ᴹ/M!")
    ax2.axvline(exp_start(c), color=GREY, lw=0.8, ls=":")
    ax2.text(exp_start(c) + 0.2, 1e-14, "bound holds from here\n(M ≥ start = 6)", color=GREY, fontsize=9)
    ax2.set_xlabel("M (terms kept)"); ax2.set_ylabel("size")
    ax2.set_title("exp 1 · exp (−1): the corner shrinks,\nso the product is exactly 1")
    ax2.legend(frameon=False, loc="lower left", fontsize=9)
    fig.tight_layout()
    fig.savefig(OUT / "series_product.png", dpi=130)
    print("wrote figures/series_product.png")


if __name__ == "__main__":
    main()
