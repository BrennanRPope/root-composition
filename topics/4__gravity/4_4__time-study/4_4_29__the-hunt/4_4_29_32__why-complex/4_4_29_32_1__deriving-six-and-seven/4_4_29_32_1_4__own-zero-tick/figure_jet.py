"""Round 68: the whole jet between the raw value and the log ruler. Left: partial sums of the jet's turn part at the
tick's element close in on one radian; at two ninths read as a real element they settle at arctan of two ninths. Right:
the elements in the plane with the jet's circle of convergence: the tick's element inside, the meeting's element
1 + 2i/9 just outside, and the edge point i where the lift loses its turn."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np, cmath

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent


def jet(a, N):
    return sum((-1) ** (n + 1) * (1j) ** (n - 1) * a ** n / n for n in range(1, N + 1))


tick = (cmath.exp(1j) - 1) / 1j
meet = 1 + 2j / 9
Ns = list(range(1, 81))
fig, (a1, a2) = plt.subplots(1, 2, figsize=(12, 5))
a1.plot(Ns, [jet(tick, N).real for N in Ns], "o-", ms=3, color="#2a5aa0", label="tick's element: closes in on one radian")
a1.plot(Ns, [jet(2 / 9, N).real for N in Ns], "s-", ms=3, color="#d07a10", label="two ninths as an element: arctan of two ninths")
a1.axhline(1, color="#555", ls="--"); a1.axhline(2 / 9, color="#555", ls=":")
a1.set_xlabel("terms of the jet"); a1.set_ylabel("turn part of the sum (radians)")
a1.set_ylim(0, 1.35); a1.legend(fontsize=9, loc="center right")
a1.set_title("the jet sums to the log ruler: the identity, no new number", fontsize=11)
t = np.linspace(0, 2 * np.pi, 300)
a2.plot(np.cos(t), np.sin(t), color="#999", label="where the jet converges (size below one)")
a2.plot(tick.real, tick.imag, "o", ms=9, color="#2a5aa0"); a2.text(tick.real - 0.07, tick.imag + 0.08, "tick's element\n(inside)", fontsize=9, ha="right")
a2.plot(meet.real, meet.imag, "o", ms=9, color="#b04040"); a2.text(meet.real + 0.07, meet.imag - 0.25, "meeting, 1 + 2i/9\n(just outside)", fontsize=9)
a2.plot(0, 1, "x", ms=10, color="#555"); a2.text(0.05, 1.05, "edge: the lift reaches zero", fontsize=9)
a2.set_aspect("equal"); a2.set_xlim(-1.3, 1.9); a2.set_ylim(-1.3, 1.4)
a2.axhline(0, color="#ddd", lw=0.8); a2.axvline(0, color="#ddd", lw=0.8)
a2.set_title("the jet carries the tick but not the meeting", fontsize=11)
for ax in (a1, a2):
    for sp in ("top", "right"):
        ax.spines[sp].set_visible(False)
fig.tight_layout()
save_small(fig, here / "figures" / "jet.png")
