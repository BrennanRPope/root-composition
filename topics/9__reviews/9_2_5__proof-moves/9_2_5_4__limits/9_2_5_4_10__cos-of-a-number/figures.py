"""Pictures for 9.2.5.4.10, cos and sin of a number. Run: python3 figures.py (needs matplotlib).

cos-of-a-number.png, drawn with exact fractions:
  left (widths, log scale): the number X = pi/4 is a run of brackets (Machin's cuts over 4). At each step k the bracket for cos X
  is cos's partial sum at X's lower cut, widened by the rest of the series and by the ceiling C(M) (expSumCeiling, page 9.2.5.4.16) times X's width
  (the same cuts as `trigLo` and `trigHi` in Lean), then the largest lower and smallest upper cut so far.
  The brackets close on cos (pi/4) = 0.70710678...
  right: why the widening is enough: the series moves slowly. For fractions s, t in [-M, M], cos's partial sums
  differ by at most |s - t| times C(M); here the true gap beside that bound, for t = 0.6 and many s.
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


def term(x, n):
    return x ** n / math.factorial(n)


def series(x, N):
    return sum(cw(k) * term(x, k) for k in range(N))


def exp_sum(x, N):
    return sum(term(x, k) for k in range(N))


def exp_start(x):
    return math.ceil(2 * x) + 2


def exp_bound(M):
    K = exp_start(M)
    return exp_sum(M, K) + 2 * term(M, K)


def greg(x, n):
    return sum((-1) ** k * x ** (2 * k + 1) / (2 * k + 1) for k in range(n))


def machin_lo(N):
    return 16 * greg(F(1, 5), 2 * N) - 4 * greg(F(1, 239), 2 * N + 1)


def machin_hi(N):
    return 16 * greg(F(1, 5), 2 * N + 1) - 4 * greg(F(1, 239), 2 * N)


def main():
    lines = []
    steps = range(0, 9)
    xlo = [machin_lo(k) / 4 for k in steps]
    xhi = [machin_hi(k) / 4 for k in steps]
    M = abs(xlo[0]) + abs(xhi[0])
    K = exp_start(M)
    B = exp_bound(M)
    lines.append(f"X = pi/4 from Machin's cuts: M = {float(M):.6f}, start = {K}, C(M) = {float(B):.6f}")
    a = [series(xlo[k], k + K) - 2 * term(M, k + K) - B * (xhi[k] - xlo[k]) for k in steps]
    b = [series(xlo[k], k + K) + 2 * term(M, k + K) + B * (xhi[k] - xlo[k]) for k in steps]
    for k in steps:
        for j in steps:
            assert a[k] <= b[j], (k, j)
    lines.append("cuts never cross (a k <= b j for k, j <= 8): ok")
    lo = [max(a[: k + 1]) for k in steps]
    hi = [min(b[: k + 1]) for k in steps]
    target = math.sqrt(2) / 2
    for k in steps:
        assert float(lo[k]) <= target <= float(hi[k])
        lines.append(f"step {k}: cos(pi/4) in [{float(lo[k]):.12f}, {float(hi[k]):.12f}], width {float(hi[k] - lo[k]):.2e}")

    # the series moves slowly
    t = F(3, 5)
    Mb = F(3, 2)
    Bb = exp_bound(Mb)
    ds, gaps, bounds = [], [], []
    for i in range(1, 30):
        s = t + F(i, 40)
        if s > Mb:
            break
        for N in (4, 8, 16):
            assert abs(series(s, N) - series(t, N)) <= abs(s - t) * Bb
        ds.append(float(s - t)); gaps.append(abs(float(series(s, 20) - series(t, 20))))
        bounds.append(float(abs(s - t) * Bb))
    lines.append(f"partial sums within |s - t| * C(3/2) = |s - t| * {float(Bb):.4f} for t = 0.6, s up to 1.5, N = 4, 8, 16: ok")

    fig, (l, r) = plt.subplots(1, 2, figsize=(11, 4.6))
    ks = list(steps)
    widths = [float(hi[k] - lo[k]) for k in steps]
    l.semilogy(ks, widths, "o-", color=BLUE, ms=4, label="width of the bracket for cos X")
    l.semilogy(ks, [float(xhi[k] - xlo[k]) for k in steps], "s--", color=GREY, ms=3, label="width of X's bracket")
    l.set_xlabel("step k")
    l.set_title(f"cos of the number π/4: step 8 gives [{float(lo[-1]):.9f}, {float(hi[-1]):.9f}]", fontsize=9)
    l.legend(fontsize=8)
    r.plot(ds, gaps, "o", color=BLUE, ms=3, label="|cos's partial sum at s − at t|")
    r.plot(ds, bounds, "-", color=RED, lw=1.2, label="|s − t| · C(M) (proved bound)")
    r.set_xlabel("|s − t|  (t = 0.6)"); r.set_title("The series moves slowly", fontsize=9)
    r.legend(fontsize=8)
    fig.tight_layout()
    fig.savefig(OUT / "cos-of-a-number.png", dpi=130)
    lines.append("wrote figures/cos-of-a-number.png")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
