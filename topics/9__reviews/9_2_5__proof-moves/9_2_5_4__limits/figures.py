"""Pictures for 9.2.5.4, limits in moves. Run: python3 figures.py (needs matplotlib).

brackets.png: e as a number made of brackets. Left: at each step N the lower cut s N = 1/0! + ... + 1/N! (climbing)
and the upper cut u N = s N + 1/(N!·N) (coming down) pinch together; the staircase (1 + 1/n)^n climbs underneath
every upper cut. Right: the gap u N - s N on a log scale, falling faster than any fixed ratio.
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from fractions import Fraction
from math import factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
OUT.mkdir(exist_ok=True)
GOLD, RED, GREEN, GREY = "#c99a06", "#c0392b", "#1e8449", "#9aa0a6"

def s(N):
    return sum(Fraction(1, factorial(k)) for k in range(N + 1))

def u(N):
    return s(N) + Fraction(1, factorial(N) * N)

Ns = list(range(1, 9))
fig, (ax, bx) = plt.subplots(1, 2, figsize=(12, 4.8))
for N in Ns:
    ax.plot([N, N], [float(s(N)), float(u(N))], color=GOLD, lw=3, solid_capstyle="butt")
ax.plot(Ns, [float(s(N)) for N in Ns], "o", color=GREEN, label="lower cut s N (climbs)")
ax.plot(Ns, [float(u(N)) for N in Ns], "o", color=RED, label="upper cut u N (comes down)")
ax.plot(Ns, [float((1 + Fraction(1, n)) ** n) for n in Ns], "s", color=GREY, ms=4,
        label="staircase (1 + 1/n)^n, under every upper cut")
ax.axhline(2.718281828, color=GREY, lw=0.8, ls=":")
ax.text(8.1, 2.72, "e", va="center")
ax.set_xlabel("step N"); ax.set_title("e is what the brackets close on")
ax.set_ylim(1.9, 3.1); ax.legend(loc="lower right", fontsize=8)
gaps = [float(u(N) - s(N)) for N in Ns]
bx.semilogy(Ns, gaps, "o-", color=GOLD)
bx.set_xlabel("step N"); bx.set_title("the gap u N - s N = 1/(N!·N)")
for N, g in zip(Ns, gaps):
    bx.text(N + 0.1, g, f"{g:.0e}", fontsize=7)
fig.tight_layout()
fig.savefig(OUT / "brackets.png", dpi=110)
print("wrote figures/brackets.png")
for N in (1, 5, 10):
    print(f"N={N}: s={float(s(N)):.10f} u={float(u(N)):.10f}")
