"""Pictures for 9.2.5.4.3, equality of numbers. Run: python3 figures.py (needs matplotlib).

equality.png, drawn from the Lean definitions with exact fractions:
  left: e as built on page 9.2.5.4 (lower cut s(n+1) = 1/0! + ... + 1/(n+1)!, upper cut s + 1/(N!·N)) and exp 1 as built
  on page 9.2.5.4.1 (lower cut the series sum, upper cut sum + 2 · next term), drawn as brackets at each step, minus
  2.718281828 so the narrowing shows. The two brackets overlap at every step: Lean proves e = exp 1.
  right: e against 2.7183. The brackets share a point for a while, then part for good at step 5: different numbers.
"""
import math
from fractions import Fraction as F
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
OUT.mkdir(exist_ok=True)
GOLD, RED, BLUE, GREY = "#c99a06", "#c0392b", "#2e6fbd", "#9aa0a6"
E = F(2718281828, 10 ** 9)


def fact(k):
    return math.factorial(k)


def s(N):
    return sum(F(1, fact(k)) for k in range(N + 1))


def u(N):
    return s(N) + F(1, fact(N) * N)


def e_cuts(n):
    return s(n + 1), u(n + 1)


def exp1_cuts(n):
    m = n + 4  # expStart 1 = 4
    lo = sum(F(1, fact(k)) for k in range(m))
    return lo, lo + 2 * F(1, fact(m))


def main():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11, 4.6))
    steps = range(0, 8)
    for n in steps:
        a, b = e_cuts(n)
        c, d = exp1_cuts(n)
        ax1.plot([n - 0.12, n - 0.12], [float(a - E), float(b - E)], color=BLUE, lw=5, solid_capstyle="butt",
                 label="e (page 9.2.5.4)" if n == 0 else None)
        ax1.plot([n + 0.12, n + 0.12], [float(c - E), float(d - E)], color=GOLD, lw=5, solid_capstyle="butt",
                 label="exp 1 (page 9.2.5.4.1)" if n == 0 else None)
        shared = max(a, c) <= min(b, d)
        print(f"step {n}: e [{float(a):.9f}, {float(b):.9f}]  exp 1 [{float(c):.9f}, {float(d):.9f}]  share a point: {shared}")
    ax1.axhline(0, color=GREY, lw=0.8, ls=":")
    ax1.set_yscale("symlog", linthresh=1e-7)
    ax1.set_xlabel("step")
    ax1.set_ylabel("bracket − 2.718281828")
    ax1.set_title("Two builds of e: the brackets overlap at every step,\nso Lean proves e = exp 1")
    ax1.legend(frameon=False, loc="upper right")

    q = F(27183, 10000)
    for n in steps:
        a, b = e_cuts(n)
        sep = a > q or b < q
        ax2.plot([n, n], [float(a), float(b)], color=RED if sep else BLUE, lw=5, solid_capstyle="butt")
        print(f"step {n}: e [{float(a):.6f}, {float(b):.6f}] vs 2.7183: {'apart' if sep else 'share a point'}")
    ax2.axhline(float(q), color=GOLD, lw=1.5, label="the fraction 2.7183 (its bracket is one point)")
    ax2.set_ylim(2.716, 2.72)
    ax2.set_xlabel("step")
    ax2.set_ylabel("value")
    ax2.set_title("e against 2.7183: the brackets part at step 5\n(red), so the two are different numbers")
    ax2.legend(frameon=False, loc="lower right")
    fig.tight_layout()
    fig.savefig(OUT / "equality.png", dpi=130)
    print("wrote figures/equality.png")


if __name__ == "__main__":
    main()
