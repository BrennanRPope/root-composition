"""Figure for page 9.2.5.4.51: Watson's lemma with its error, here for h(t) = t^(λ−1)/(1 + t), λ = 1/2.

Since 1/(1 + t) = 1 − t + t² − … and the leftover after N terms is (−t)^N/(1 + t), at most t^N in size for every
t > 0, the curve e^(−xt)·h(t) stays within K·t^(λ+N−1)·e^(−xt) (K = 1) of the main height
Σ_{n<N} (−1)^n·t^(λ+n−1)·e^(−xt). That is the hypothesis of the theorem, for every t > 0 at once.
Left: at x = 4 and N = 2, the curve inside the band main ± error.
Right: for x from 1 to 40 and N = 1, 2, 3, the gap |∫₀^∞ e^(−xt) h(t) dt − Σ_{n<N} (−1)^n Γ(λ+n) x^(−(λ+n))| against
the theorem's bound Γ(λ+N)·x^(−(λ+N)); every gap sits under its bound.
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


lam = 0.5


def h(t):
    return t ** (lam - 1) / (1 + t)


def integral(x):
    # substitute t = u² to remove the 1/√t end at 0
    return integrate.quad(lambda u: 2 * u ** (2 * lam - 1) * math.exp(-x * u * u) / (1 + u * u), 0, math.inf,
                          limit=400, epsabs=1e-14, epsrel=1e-12)[0]


def main_sum(x, N):
    return sum((-1) ** n * math.gamma(lam + n) * x ** (-(lam + n)) for n in range(N))


def bound(x, N):
    return math.gamma(lam + N) * x ** (-(lam + N))


fig, (L, R) = plt.subplots(1, 2, figsize=(11, 4.4))
x0, N0 = 4.0, 2
t = np.linspace(0.02, 1.5, 400)
curve = np.exp(-x0 * t) * h(t)
main = np.exp(-x0 * t) * sum((-1) ** n * t ** (lam + n - 1) for n in range(N0))
err = np.exp(-x0 * t) * t ** (lam + N0 - 1)
L.fill_between(t, main - err, main + err, color="tab:orange", alpha=0.3, label="main ± error")
L.plot(t, main, color="tab:orange", lw=1, label="main: (t^(−1/2) − t^(1/2))·e^(−4t)")
L.plot(t, curve, color="tab:blue", lw=2, label="curve: t^(−1/2)/(1 + t)·e^(−4t)")
L.set_ylim(-0.2, 3.5)
L.set_xlabel("t")
L.set_title("The curve stays in the band at every t > 0  (x = 4, N = 2)")
L.legend(fontsize=8)

xs = np.linspace(1, 40, 60)
rows = []
for N, mk in [(1, "o"), (2, "s"), (3, "^")]:
    gaps = [abs(integral(x) - main_sum(x, N)) for x in xs]
    bds = [bound(x, N) for x in xs]
    R.loglog(xs, gaps, mk, ms=3, label=f"gap, N = {N}")
    R.loglog(xs, bds, "-", lw=1, color=R.lines[-1].get_color(), label=f"bound Γ(λ+{N})·x^(−(λ+{N}))")
    rows.append((N, gaps, bds))
R.set_xlabel("x")
R.set_title("Every gap sits under the theorem's bound")
R.legend(fontsize=7, loc="lower left")
fig.tight_layout()
save_small(fig, "figures/watson-error.png", dpi=110)

print("h(t) = t^(-1/2)/(1+t), lambda = 1/2, K = 1")
print(" x     integral    N  main sum    gap          bound        gap <= bound")
ok = True
for x in [1, 2, 5, 10, 20, 40]:
    I = integral(x)
    for N in (1, 2, 3):
        g = abs(I - main_sum(x, N)); b = bound(x, N); ok = ok and g <= b
        print(f"{x:3d}  {I:.8f}  {N}  {main_sum(x, N):.8f}  {g:.3e}  {b:.3e}  {g <= b}")
print("all gaps under their bounds:", ok)
