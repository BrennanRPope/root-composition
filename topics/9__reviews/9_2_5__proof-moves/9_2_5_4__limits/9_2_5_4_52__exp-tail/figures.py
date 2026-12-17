"""Figure for page 9.2.5.4.52: the far end's sum, the area under e^(−t) from X out to infinity is e^(−X).

Left: e^(−t) with the strip from X to X + j shaded (its area e^(−X) − e^(−(X + j)), by the antiderivative) and the
leftover past X + j (e^(−(X + j)), at most 2/(1 + j)). Right: for X = 1, the area out to X + j against e^(−X), with
the bound 2/(1 + j) the proof uses; the gap is always under it.
Run from this folder: python3 figures.py
"""
import io
import math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from PIL import Image


def save_small(fig, path, **kw):
    """Save a figure as a 256-colour palette PNG (the repo's figure rule)."""
    buf = io.BytesIO()
    fig.savefig(buf, format="png", **kw)
    Image.open(buf).convert("RGB").quantize(256).save(path, optimize=True)


X, J = 1.0, 3
fig, (a1, a2) = plt.subplots(1, 2, figsize=(10, 3.8))
t = np.linspace(0, 7, 400)
a1.plot(t, np.exp(-t), color="#1f4e79", lw=2, label="e^(−t)")
s = np.linspace(X, X + J, 200)
a1.fill_between(s, np.exp(-s), color="#9ecae1", label=f"X to X + j: e^(−X) − e^(−(X + j))")
r = np.linspace(X + J, 7, 200)
a1.fill_between(r, np.exp(-r), color="#fdae6b", label="leftover: e^(−(X + j)) ≤ 2/(1 + j)")
a1.set_xlabel("t"); a1.set_title(f"The far end's sum, X = {X:g}, j = {J}")
a1.legend(fontsize=8)

js = np.arange(0, 41)
gaps = [math.exp(-(X + j)) for j in js]  # the leftover past X + j, the exact gap
bounds = [2 / (1 + j) for j in js]
a2.semilogy(js, gaps, "o", ms=3, color="#1f4e79", label="gap |area to X + j − e^(−X)|")
a2.semilogy(js, bounds, "-", color="#d95f0e", label="bound 2/(1 + j)")
a2.set_xlabel("j"); a2.set_title("The gap shrinks under the bound")
a2.legend(fontsize=8)
fig.tight_layout()
save_small(fig, "figures/exp-tail.png", dpi=110)

ok = all(g <= b for g, b in zip(gaps, bounds))
print(f"X = {X:g}: e^(-X) = {math.exp(-X):.6f}")
for j in (0, 1, 5, 10, 40):
    print(f"j = {j:2d}: area to X + j = {math.exp(-X) - math.exp(-(X + j)):.6f}, gap = {gaps[j]:.3e}, bound = {bounds[j]:.3e}")
print(f"all gaps under their bounds: {ok}")
