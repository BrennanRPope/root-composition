"""Pictures for 9.2.5.4.2, adding and multiplying numbers. Run: python3 figures.py (needs matplotlib).

arithmetic.png, drawn from the Lean definitions in Lean_9_2_5_4_2__Arithmetic.lean with exact fractions:
  left: multiplying two numbers at or above 0. x = e is a bracket on the horizontal axis, y = e on the vertical
  axis. The product's lower cut is the area of the inner square (lower times lower), the upper cut the area of the
  outer square (upper times upper); the L-shaped band between them is the gap (step 0).
  right: the gap at each step for e, for e + e, for e · e (lower times lower) and for e · exp(-1) (the general
  product, with slides). Every gap closes; the product's gap is a fixed multiple of the inputs' gaps.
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
GOLD, RED, GREEN, BLUE, GREY = "#c99a06", "#c0392b", "#1e8449", "#2e6fbd", "#9aa0a6"


def exp_term(x, k):
    t = F(1)
    for j in range(k):
        t = t * x / (j + 1)
    return t


def exp_start(x):
    return max(0, math.ceil(2 * x)) + 2


def alt(a, n):
    return sum((-1) ** k * a(k) for k in range(n))


def exp_num(x):
    """exp x as a function step -> (lower cut, upper cut), as in Lean_9_2_5_4_1__ExpLogCos.lean."""
    x = F(x)
    if x >= 0:
        def cuts(n):
            m = n + exp_start(x)
            s = sum(exp_term(x, k) for k in range(m))
            return s, s + 2 * exp_term(x, m)
        return cuts
    y = -x
    K = exp_start(y)

    def cuts(n):
        a = lambda k: exp_term(y, k)
        return alt(a, 2 * K + 2 * n), alt(a, 2 * K + 2 * n + 1)
    return cuts


def of_rat(q):
    return lambda n: (F(q), F(q))


def add(x, y):
    return lambda n: (x(n)[0] + y(n)[0], x(n)[1] + y(n)[1])


def neg(x):
    return lambda n: (-x(n)[1], -x(n)[0])


def sub(x, y):
    return add(x, neg(y))


def scale(c, x):
    c = F(c)
    if c >= 0:
        return lambda n: (c * x(n)[0], c * x(n)[1])
    return neg(scale(-c, x))


def mul_nonneg(x, y):
    assert x(0)[0] >= 0 and y(0)[0] >= 0
    return lambda n: (x(n)[0] * y(n)[0], x(n)[1] * y(n)[1])


def mul(x, y):
    a, b = -x(0)[0], -y(0)[0]
    return sub(sub(sub(mul_nonneg(add(x, of_rat(a)), add(y, of_rat(b))), scale(a, y)), scale(b, x)), of_rat(a * b))


def main():
    e, einv = exp_num(1), exp_num(-1)
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11, 4.6))

    for n in (0, 2):
        lo, hi = e(n)
        p = mul_nonneg(e, e)(n)
        print(f"step {n}: e in [{float(lo):.6f}, {float(hi):.6f}], e*e in [{float(p[0]):.6f}, {float(p[1]):.6f}]")
    lo, hi = e(0)
    ax1.add_patch(plt.Rectangle((0, 0), float(hi), float(hi), color=GOLD, alpha=0.35, lw=0))
    ax1.add_patch(plt.Rectangle((0, 0), float(lo), float(lo), color="white", lw=0))
    ax1.add_patch(plt.Rectangle((0, 0), float(lo), float(lo), fill=False, ec=GREEN, lw=1.5,
                                label=f"lower × lower = {float(lo * lo):.3f}"))
    ax1.add_patch(plt.Rectangle((0, 0), float(hi), float(hi), fill=False, ec=RED, lw=1.5,
                                label=f"upper × upper = {float(hi * hi):.3f}"))
    ax1.set_xlim(2.55, 2.8)
    ax1.set_ylim(2.55, 2.8)
    ax1.set_aspect("equal")
    ax1.set_xlabel(f"x = e, step 0 bracket [{float(lo):.3f}, {float(hi):.3f}]")
    ax1.set_ylabel("y = e, same bracket")
    ax1.set_title("e · e at step 0 (top corner of the squares):\nthe shaded band is the product's gap")
    ax1.legend(frameon=False, loc="upper right", fontsize=8)

    steps = range(0, 8)
    series = [("e", e, GREY), ("e + e", add(e, e), BLUE), ("e · e", mul_nonneg(e, e), GOLD),
              ("e · exp(−1), general product", mul(e, einv), RED)]
    for name, x, col in series:
        gaps = [float(x(n)[1] - x(n)[0]) for n in steps]
        ax2.semilogy(list(steps), gaps, "o-", color=col, label=name)
        print(f"{name}: gaps " + ", ".join(f"{g:.2e}" for g in gaps))
    lo, hi = mul(e, einv)(6)
    print(f"e * exp(-1) at step 6: [{float(lo):.6f}, {float(hi):.6f}] (Lean: 0.999 <= it <= 1.001)")
    ax2.set_xlabel("step")
    ax2.set_ylabel("gap (upper cut − lower cut)")
    ax2.set_title("Every gap closes")
    ax2.legend(frameon=False)
    fig.tight_layout()
    fig.savefig(OUT / "arithmetic.png", dpi=130)
    print("wrote figures/arithmetic.png")


if __name__ == "__main__":
    main()
