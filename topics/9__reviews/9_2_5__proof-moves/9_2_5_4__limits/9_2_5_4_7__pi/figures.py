"""Pictures for 9.2.5.4.7, π as a number. Run: python3 figures.py (needs matplotlib).

pi.png, drawn with exact Gaussian integers and fractions:
  left: the circle operation's circle |1 + a| = 1 around the wall −1. Machin's steps: four steps of slope 1/5
  (a = lens image of 5 + i) and one step back of slope 1/239 land exactly on a = −1 + i, the quarter step. π is
  how far the turning runs from 0 round to −2.
  right: the gap of Machin's bracket after N rounds (exact) against the bound 20/(4N + 1) that Lean proves, which
  is what makes the brackets close on one number.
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


def gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def lift_point(w):
    """a with 1 + a = W / conj(W), as floats."""
    re, im = w
    n = re * re + im * im
    # W / conj W = W^2 / |W|^2
    sq = gmul(w, w)
    return (sq[0] / n - 1, sq[1] / n)


def greg(x, n):
    return sum((-1) ** k * x ** (2 * k + 1) / (2 * k + 1) for k in range(n))


def machin(N):
    lo = 16 * greg(F(1, 5), 2 * N) - 4 * greg(F(1, 239), 2 * N + 1)
    hi = 16 * greg(F(1, 5), 2 * N + 1) - 4 * greg(F(1, 239), 2 * N)
    return lo, hi


def main():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11, 4.8))
    th = [2 * math.pi * k / 400 for k in range(401)]
    ax1.plot([-1 + math.cos(a) for a in th], [math.sin(a) for a in th], color=GREY, lw=1, label="|1 + a| = 1")
    w = (1, 0)
    pts = [lift_point(w)]
    for _ in range(4):
        w = gmul(w, (5, 1)); pts.append(lift_point(w))
    w = gmul(w, (239, -1)); pts.append(lift_point(w))
    print("Machin: (5 + i)^4 (239 − i) =", w)
    xs, ys = zip(*pts)
    ax1.plot(xs[:5], ys[:5], "o-", color=GOLD, ms=4, label="four steps of slope 1/5")
    ax1.plot(xs[4:], ys[4:], "o-", color=RED, ms=4, label="one step back of slope 1/239")
    ax1.plot([-1], [1], "*", color=BLUE, ms=12, label="lands on a = −1 + i, the quarter step")
    ax1.plot([0, -2], [0, 0], "s", color="black", ms=5)
    ax1.text(0.05, -0.15, "0", fontsize=10); ax1.text(-2.2, -0.15, "−2", fontsize=10)
    ax1.plot([-1], [0], "x", color=GREY); ax1.text(-0.95, -0.15, "wall −1", color=GREY, fontsize=9)
    ax1.set_aspect("equal"); ax1.set_xlim(-2.4, 0.5); ax1.set_ylim(-1.3, 1.4)
    ax1.set_title("The circle operation's circle: Machin's steps\nreach the quarter step exactly")
    ax1.legend(frameon=False, fontsize=8, loc="lower left")

    Ns = list(range(0, 23))
    gaps = []
    for N in Ns:
        lo, hi = machin(N)
        gaps.append(hi - lo)
        print(f"N = {N:2d}: {float(lo):.15f} ≤ π ≤ {float(hi):.15f}, gap {float(hi - lo):.3e}, bound 20/(4N+1) = {20 / (4 * N + 1):.3e}")
    ax2.semilogy(Ns, [float(g) for g in gaps], "o-", color=BLUE, label="gap of the Machin bracket (exact)")
    ax2.semilogy(Ns, [20 / (4 * N + 1) for N in Ns], "s--", color=GOLD, label="bound proved in Lean: 20/(4N + 1)")
    ax2.set_xlabel("rounds N"); ax2.set_ylabel("gap")
    ax2.set_title("The brackets close on one number, π: the loose bound\nis enough to close; the real gap shrinks 625 times a round")
    ax2.legend(frameon=False, fontsize=9, loc="lower left")
    fig.tight_layout()
    fig.savefig(OUT / "pi.png", dpi=130)
    print("wrote figures/pi.png")


if __name__ == "__main__":
    main()
