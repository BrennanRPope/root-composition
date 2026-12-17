"""Figure for page 9.2.5.4.50: B(a, b)·Γ(a + b) = Γ(a)·Γ(b), here for a = 2, b = 3/2.

Left: the surface t^(a+b−1)·w^(a−1)·e^(−t(1+w)) over the quarter-plane, with one row (t fixed) and one column
(w fixed) marked. The row holds Γ(b)'s height at t times a piece of Γ(a); the column holds Beta's height at w times a
piece of Γ(a+b).
Right: the step products the proof compares, for steps j = 0, 1, 2, ...: a Beta step times a Γ(a+b) step climbs up
to Γ(a)·Γ(b) from below, and a Γ(b) step times a Γ(a) step climbs up to Γ(a+b)·B(a, b). Both settle on the same
number, Γ(2)·Γ(3/2) = √π/2 (known math, printed for comparison).
Steps: Γ from 2^(−(j+1)) to j + 1, Beta from 2^(−(j+1)) to 2^(j+1), as on pages 9.2.5.4.33 and 9.2.5.4.48.
Run from this folder: python3 figures.py
"""
import io
import math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from PIL import Image
from scipy import integrate


def save_small(fig, path, **kw):
    """Save a figure as a 256-colour palette PNG (the repo's figure rule)."""
    buf = io.BytesIO()
    fig.savefig(buf, format="png", **kw)
    Image.open(buf).convert("RGB").quantize(256).save(path, optimize=True)


a, b = 2.0, 1.5


def gamma_piece(s, lo, hi):
    return integrate.quad(lambda t: t ** (s - 1) * math.exp(-t), lo, hi, limit=200)[0]


def beta_piece(lo, hi):
    return integrate.quad(lambda w: w ** (a - 1) * (1 + w) ** (-(a + b)), lo, hi, limit=200)[0]


def inner(j):
    return 2.0 ** (-(j + 1))


steps = range(0, 12)
p1 = [beta_piece(inner(j), 2.0 ** (j + 1)) * gamma_piece(a + b, inner(j), j + 1) for j in steps]
p2 = [gamma_piece(b, inner(j), j + 1) * gamma_piece(a, inner(j), j + 1) for j in steps]
exact = math.gamma(a) * math.gamma(b)

fig, (L, R) = plt.subplots(1, 2, figsize=(11, 4.4))
T, W = np.meshgrid(np.linspace(0.01, 6, 300), np.linspace(0.01, 4, 200))
F = T ** (a + b - 1) * W ** (a - 1) * np.exp(-T * (1 + W))
L.contourf(T, W, F, levels=30, cmap="viridis")
L.axvline(1.5, color="white", lw=2)
L.axhline(0.8, color="orange", lw=2)
L.text(1.6, 3.6, "row at t = 1.5:\nΓ(b)'s height × a piece of Γ(a)", color="white", fontsize=9, va="top")
L.text(3.3, 0.95, "column at w = 0.8:\nBeta's height × a piece of Γ(a+b)", color="orange", fontsize=9)
L.set_xlabel("t")
L.set_ylabel("w")
L.set_title("t^(a+b−1) w^(a−1) e^(−t(1+w)),  a = 2, b = 3/2")
R.plot(list(steps), p1, "o-", label="Beta step × Γ(a+b) step  (≤ Γ(a)Γ(b))")
R.plot(list(steps), p2, "s-", label="Γ(b) step × Γ(a) step  (≤ Γ(a+b)B(a,b))")
R.axhline(exact, color="gray", ls="--", label="Γ(2)Γ(3/2) = √π/2")
R.set_xlabel("step j")
R.set_ylabel("product of steps")
R.set_title("Both products climb to the same number")
R.legend(fontsize=8, loc="lower right")
fig.tight_layout()
save_small(fig, "figures/beta-times-gamma.png", dpi=110)

print("a = 2, b = 3/2")
print(f"Gamma(a)Gamma(b) = {exact:.6f};  Gamma(a+b)B(a,b) = {math.gamma(a + b) * beta_piece(0, math.inf):.6f}")
print("j  Beta step x Gamma(a+b) step   Gamma(b) step x Gamma(a) step")
for j in steps:
    print(f"{j:2d}  {p1[j]:.6f}                      {p2[j]:.6f}")
