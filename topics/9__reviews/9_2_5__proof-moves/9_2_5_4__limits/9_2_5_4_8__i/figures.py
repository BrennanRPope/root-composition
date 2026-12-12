"""Pictures for 9.2.5.4.8, i from the operation. Run: python3 figures.py (needs matplotlib).

i.png, drawn with exact fractions:
  left: the line has no half of the half turn. 1 + q∘q = (1 + q)² never drops below 0, so q∘q never reaches −2,
  whose lift is −1. The quarter turn (x, y) ↦ (−y, x) steps 1 → i → −1 → −i → 1; the pairs it visits are
  (cos's sign, sin's sign) for n = 0, 1, 2, 3.
  right: the sums of exp's series at i·t for t = 3.1416 (right end of π's four-place bracket), each term a quarter
  turn on from the one before; the sums walk round and land on −1.
"""
from fractions import Fraction as F
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
OUT.mkdir(exist_ok=True)
GOLD, RED, BLUE, GREY = "#c99a06", "#c0392b", "#2e6fbd", "#9aa0a6"


def turn(p):
    return (-p[1], p[0])


def cw(n):
    return [1, 0, -1, 0][n % 4]


def sw(n):
    return [0, 1, 0, -1][n % 4]


def exp_i_sums(t, N):
    sums, term, s = [], F(1), (F(0), F(0))
    for n in range(N):
        s = (s[0] + cw(n) * term, s[1] + sw(n) * term)
        sums.append(s)
        term = term * t / (n + 1)
    return sums


def main():
    lines = []
    # the line: 1 + q∘q = (1 + q)^2 >= 0
    qs = [F(k, 10) for k in range(-40, 21)]
    for q in qs:
        assert 1 + (q + q + q * q) == (1 + q) ** 2 >= 0
    lines.append("1 + q∘q = (1 + q)^2 >= 0 for q in -4..2 step 0.1: ok (never -1, so q∘q never -2)")
    # the quarter turn steps the patterns
    p = (1, 0)
    for n in range(8):
        assert p == (cw(n), sw(n)), (n, p)
        p = turn(p)
    lines.append("quarter turn steps (cw n, sw n) to (cw (n+1), sw (n+1)) for n = 0..7: ok")
    t = F(31416, 10000)
    sums = exp_i_sums(t, 30)
    last = sums[-1]
    lines.append(f"sum of 30 terms of exp at i*3.1416: re = {float(last[0]):.10f}, im = {float(last[1]):.10f}")
    assert abs(last[0] + 1) < F(1, 10000) and -F(1, 100000) < last[1] < 0
    t2 = F(31415, 10000)
    last2 = exp_i_sums(t2, 30)[-1]
    lines.append(f"sum of 30 terms of exp at i*3.1415: re = {float(last2[0]):.10f}, im = {float(last2[1]):.10f}")
    assert abs(last2[0] + 1) < F(1, 10000) and last2[1] > F(9, 100000)

    fig, (a0, a, b) = plt.subplots(1, 3, figsize=(15, 5))
    # left
    xs = [float(q) for q in qs]
    a0.plot(xs, [float(1 + q + q + q * q) for q in qs], color=BLUE, lw=1.5)
    a0.axhline(-1, color=RED, lw=1, ls="--")
    a0.text(-3.9, -0.8, "−1, the half turn's lift", color=RED, fontsize=9)
    a0.axhline(0, color="#ddd", lw=0.8); a0.axvline(0, color="#ddd", lw=0.8)
    a0.set_xlabel("q, a fraction on the line"); a0.set_ylabel("lift of q∘q = (1 + q)²")
    a0.set_ylim(-1.5, 6)
    a0.set_title("On the line, q∘q never lifts to −1", fontsize=9)
    pts = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    names = ["1", "i", "−1", "−i"]
    for k, (pt, nm) in enumerate(zip(pts, names)):
        nx = pts[(k + 1) % 4]
        a.annotate("", xy=(nx[0] * 0.95 + 0.0, nx[1] * 0.95), xytext=(pt[0] * 0.95, pt[1] * 0.95),
                   arrowprops=dict(arrowstyle="->", color=BLUE, connectionstyle="arc3,rad=0.35"))
        a.plot(*pt, "o", color=GOLD if nm == "i" else BLUE)
        a.text(pt[0] + 0.08, pt[1] + 0.08, f"{nm} = ({cw(k)}, {sw(k)})", fontsize=9)
    a.set_xlim(-1.6, 1.9); a.set_ylim(-1.5, 1.5); a.set_aspect("equal")
    a.axhline(0, color="#ddd", lw=0.8); a.axvline(0, color="#ddd", lw=0.8)
    a.set_title("The quarter turn steps (cos's sign, sin's sign)", fontsize=9)
    # right
    xs = [0.0] + [float(s[0]) for s in sums]
    ys = [0.0] + [float(s[1]) for s in sums]
    b.plot(xs, ys, "-o", color=BLUE, ms=3, lw=1)
    b.plot([-1], [0], "*", color=GOLD, ms=14, label="−1")
    th = [k / 100 * 6.2832 for k in range(101)]
    import math
    b.plot([math.cos(x) for x in th], [math.sin(x) for x in th], color=GREY, lw=0.8, ls=":")
    b.set_aspect("equal"); b.axhline(0, color="#ddd", lw=0.8); b.axvline(0, color="#ddd", lw=0.8)
    b.set_title("Sums of exp's series at i·3.1416 land on −1", fontsize=9)
    b.legend(fontsize=8)
    fig.tight_layout()
    fig.savefig(OUT / "i.png", dpi=120)
    lines.append("wrote figures/i.png")
    (HERE / "figures_output.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
