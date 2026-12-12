"""Pictures for 9.2.5.4.5, sin and cos² + sin² = 1. Run: python3 figures.py (needs matplotlib).

sin.png, drawn from the Lean definitions with exact fractions:
  left: the points (first M terms of cos t, first M terms of sin t) for t from 0 to 6, for M = 4, 8, 12, 16. As M
  grows the curve closes onto the unit circle: cos² t + sin² t = 1.
  right: at t = 1, how far (first M of cos)² + (first M of sin)² is from 1, and the bound Lean proves,
  2 · (2|t|)ᴹ/M!, once M is past the start (6 for t = 1).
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
CW = [1, 0, -1, 0]  # cos's sign pattern
SW = [0, 1, 0, -1]  # sin's sign pattern


def exp_term(t, n):
    return F(t) ** n / math.factorial(n)


def cos_partial(t, M):
    return sum(CW[n % 4] * exp_term(t, n) for n in range(M))


def sin_partial(t, M):
    return sum(SW[n % 4] * exp_term(t, n) for n in range(M))


def main():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11, 4.8))
    ts = [F(k, 20) for k in range(0, 121)]
    for M, col in [(4, GREY), (8, GOLD), (12, RED), (16, BLUE)]:
        xs = [float(cos_partial(t, M)) for t in ts]
        ys = [float(sin_partial(t, M)) for t in ts]
        ax1.plot(xs, ys, color=col, lw=1.6, label=f"first {M} terms")
    th = [2 * math.pi * k / 400 for k in range(401)]
    ax1.plot([math.cos(a) for a in th], [math.sin(a) for a in th], ":", color="black", lw=0.8, label="unit circle")
    ax1.set_xlim(-1.6, 1.6); ax1.set_ylim(-1.6, 1.6); ax1.set_aspect("equal")
    ax1.set_xlabel("cos t (partial sum)"); ax1.set_ylabel("sin t (partial sum)")
    ax1.set_title("(cos t, sin t) from the series, t from 0 to 6:\nmore terms close onto the circle")
    ax1.legend(frameon=False, fontsize=8, loc="upper right")

    t = F(1)
    start = math.ceil(2 * (2 * abs(t))) + 2
    Ms = list(range(2, 21))
    gaps, bounds = [], []
    for M in Ms:
        c, s = cos_partial(t, M), sin_partial(t, M)
        gap = abs(c * c + s * s - 1)
        bound = 2 * exp_term(2 * abs(t), M)
        gaps.append(float(gap)); bounds.append(float(bound))
        mark = "" if M < start else ("  within bound" if gap <= bound else "  OVER BOUND")
        print(f"t = 1, M = {M:2d}: |C^2 + S^2 - 1| = {float(gap):.3e}  bound 2·2^M/M! = {float(bound):.3e}{mark}")
    ax2.semilogy(Ms, [g if g > 0 else 1e-30 for g in gaps], "o-", color=BLUE, label="|(cos part)² + (sin part)² − 1| at t = 1")
    ax2.semilogy(Ms, bounds, "s--", color=GOLD, label="bound proved in Lean: 2 · 2ᴹ/M!")
    ax2.axvline(start, color=GREY, lw=0.8, ls=":")
    ax2.text(start + 0.2, 1e-14, f"bound holds from here\n(M ≥ start = {start})", color=GREY, fontsize=9)
    ax2.set_xlabel("M (terms kept)"); ax2.set_ylabel("size")
    ax2.set_title("cos² 1 + sin² 1: the corners shrink,\nso the sum is exactly 1")
    ax2.legend(frameon=False, loc="lower left", fontsize=9)
    fig.tight_layout()
    fig.savefig(OUT / "sin.png", dpi=130)
    lo = sin_partial(1, 2 * (2 * 4 + 6))
    print(f"sin 1 from the first 28 terms (the cut Lean uses): {float(lo):.10f}")
    print("wrote figures/sin.png")


if __name__ == "__main__":
    main()
