"""Pictures for 9.2.5.4.9, angle addition. Run: python3 figures.py (needs matplotlib).

angle-addition.png, drawn with exact fractions (partial sums of the series):
  left: turning by a then by b lands where turning by a + b does: the point (cos a, sin a) times
  (cos b, sin b), multiplied as pairs (page 9.2.5.4.8), is (cos (a + b), sin (a + b)). a = 0.7, b = 1.1.
  right: the square of terms i, j < M of cos a's series times cos b's, less sin a's times sin b's. The triangle
  i + j < M is exactly cos (a + b)'s first M terms; the corner i + j >= M is all that is left, and its size
  shrinks fast with M (the bound 2 (|a| + |b|)^M / M! that Lean proves, beside the true corner).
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


def cw(n):
    return [1, 0, -1, 0][n % 4]


def sw(n):
    return [0, 1, 0, -1][n % 4]


def term(x, n):
    return x ** n / math.factorial(n)


def cp(x, n):
    return cw(n) * term(x, n)


def sp(x, n):
    return sw(n) * term(x, n)


def psum(f, x, M):
    return sum(f(x, n) for n in range(M))


def main():
    lines = []
    a, b = F(7, 10), F(11, 10)
    # pattern addition
    for i in range(8):
        for j in range(8):
            assert cw(i + j) == cw(i) * cw(j) - sw(i) * sw(j)
            assert sw(i + j) == sw(i) * cw(j) + cw(i) * sw(j)
    lines.append("cw(i+j) = cw i cw j - sw i sw j and sw(i+j) = sw i cw j + cw i sw j for i, j < 8: ok")
    Ms, gaps, bounds = [], [], []
    for M in range(2, 26):
        lhs = psum(cp, a, M) * psum(cp, b, M) - psum(sp, a, M) * psum(sp, b, M)
        tri = psum(cp, a + b, M)
        Ms.append(M); gaps.append(abs(float(lhs - tri)))
        bounds.append(float(2 * term(abs(a) + abs(b), M)))
        if M >= 6:  # past expStart(|a| + |b|) = ceil(3.6) + 2 = 6
            assert abs(lhs - tri) <= 2 * term(abs(a) + abs(b), M), M
    lines.append("corner within 2 (|a|+|b|)^M / M! for a = 0.7, b = 1.1, M = 6..25: ok")
    M = 25
    c = psum(cp, a + b, M); s = psum(sp, a + b, M)
    lines.append(f"cos 1.8 = {float(c):.12f}, sin 1.8 = {float(s):.12f} (25 terms)")

    fig, (l, r) = plt.subplots(1, 2, figsize=(11, 5))
    th = [k / 200 * 2 * math.pi for k in range(201)]
    l.plot([math.cos(t) for t in th], [math.sin(t) for t in th], color=GREY, lw=0.8, ls=":")
    pts = {"a = 0.7": (psum(cp, a, M), psum(sp, a, M)), "b = 1.1": (psum(cp, b, M), psum(sp, b, M)),
           "a + b = 1.8": (c, s)}
    cols = [BLUE, "#2e9d6b", GOLD]
    for (nm, (x, y)), col in zip(pts.items(), cols):
        l.plot([0, float(x)], [0, float(y)], color=col, lw=2, label=f"(cos, sin) at {nm}")
    l.set_aspect("equal"); l.axhline(0, color="#ddd", lw=0.8); l.axvline(0, color="#ddd", lw=0.8)
    l.set_title("Turning by a, then by b, lands at a + b", fontsize=9)
    l.legend(fontsize=8, loc="lower left")
    r.semilogy(Ms, gaps, "o-", color=BLUE, ms=3, label="corner: products of partial sums − cos (a + b)'s")
    r.semilogy(Ms, bounds, "--", color=RED, label="bound Lean proves: 2 (|a| + |b|)ᴹ / M!")
    r.set_xlabel("M, terms kept"); r.legend(fontsize=8)
    r.set_title("Only the corner i + j ≥ M is left, and it shrinks", fontsize=9)
    fig.tight_layout()
    fig.savefig(OUT / "angle-addition.png", dpi=120)
    lines.append("wrote figures/angle-addition.png")
    (HERE / "figures_output.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
