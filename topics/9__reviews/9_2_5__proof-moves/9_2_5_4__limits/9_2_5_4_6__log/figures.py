"""Pictures for 9.2.5.4.6, log for every fraction y > 0. Run: python3 figures.py (needs matplotlib).

log.png, drawn from the Lean definitions with exact fractions:
  left: the brackets of log y (partial sum of 2(z + z³/3 + z⁵/5 + …), z = (y − 1)/(y + 1), plus and minus the
  geometric bound on the rest) for y from 0.05 to 12, after 2 and 6 terms, with the two bounds Lean proves for
  every y > 0: 1 − 1/y ≤ log y ≤ y − 1.
  right: the bracket width 2 · tail against the number of terms, for y = 2, 10 and 100: it shrinks by z² each
  step, so every y > 0 is reached, only more slowly the further y is from 1.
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


def z_of(y):
    return (F(y) - 1) / (F(y) + 1)


def at_sum(z, n):
    return sum(2 * z * (z * z) ** k / (2 * k + 1) for k in range(n))


def tail(z, n):
    return 2 * abs(z) * (z * z) ** n / (1 - z * z)


def cuts(y, n):
    z = z_of(y)
    s, t = at_sum(z, n), tail(z, n)
    return s - t, s + t


def main():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11, 4.8))
    ys = [F(k, 20) for k in range(1, 241)]
    for n, col in [(2, GOLD), (6, RED)]:
        lo = [float(cuts(y, n)[0]) for y in ys]
        hi = [float(cuts(y, n)[1]) for y in ys]
        ax1.fill_between([float(y) for y in ys], lo, hi, color=col, alpha=0.25, lw=0, label=f"bracket after {n} terms")
    ax1.plot([float(y) for y in ys], [math.log(y) for y in ys], color="black", lw=1.2, label="log y")
    ax1.plot([float(y) for y in ys], [float(y - 1) for y in ys], "--", color=BLUE, lw=1, label="y − 1 (proved above)")
    ax1.plot([float(y) for y in ys], [float(1 - 1 / y) for y in ys], "--", color=GREY, lw=1, label="1 − 1/y (proved below)")
    ax1.axvline(2, color=GREY, lw=0.6, ls=":")
    ax1.set_xlim(0, 12); ax1.set_ylim(-4, 4)
    ax1.set_xlabel("y"); ax1.set_ylabel("log y")
    ax1.set_title("log y for every y > 0 from one series,\nz = (y − 1)/(y + 1)")
    ax1.legend(frameon=False, fontsize=8, loc="lower right")

    Ns = list(range(0, 301, 2))
    for y, col in [(2, GOLD), (10, RED), (100, BLUE)]:
        w = [float(2 * tail(z_of(y), n)) for n in Ns]
        ax2.semilogy(Ns, w, "-", color=col, label=f"y = {y}: z² = {float(z_of(y) ** 2):.3f}")
    ax2.axhline(1e-4, color=GREY, lw=0.6, ls=":")
    ax2.set_ylim(1e-30, 1e4)
    ax2.set_xlabel("terms kept"); ax2.set_ylabel("bracket width")
    ax2.set_title("The bracket shrinks by z² each step,\nso it closes for every y > 0")
    ax2.legend(frameon=False, fontsize=9, loc="lower left")
    fig.tight_layout()
    fig.savefig(OUT / "log.png", dpi=130)

    for y, n in [(2, 6), (10, 34)]:
        lo, hi = cuts(y, n)
        print(f"log {y}: after {n} terms {float(lo):.7f} ≤ log {y} ≤ {float(hi):.7f}  (math.log: {math.log(y):.7f})")
    for y in [F(1, 10), F(1, 2), 2, 10]:
        lo, hi = cuts(y, 40)
        ok = (1 - 1 / F(y)) <= hi and lo <= F(y) - 1
        print(f"y = {float(y):5.2f}: 1 − 1/y = {float(1 - 1 / F(y)):+.4f}, cuts [{float(lo):+.6f}, {float(hi):+.6f}], y − 1 = {float(F(y) - 1):+.4f}  {'consistent' if ok else 'INCONSISTENT'}")
    print("wrote figures/log.png")


if __name__ == "__main__":
    main()
