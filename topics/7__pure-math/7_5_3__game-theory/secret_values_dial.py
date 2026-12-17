# Dec 17, 2026 (Brennan: "secret valuation"). Checks with exact fractions, then draws secret_values_dial.png.
"""Secret (private) values read through a ∘ₖ b = a + b + k·ab: the dial's exponential family of value laws."""
import io
from fractions import Fraction as F
circ = lambda a, b, k: a + b + k * a * b
# Survival (chance a secret value exceeds v): S(v) = (1 + k v)^(-alpha), the dial's exponential.
# k < 0, alpha = -1: uniform on [0, -1/k]; k > 0, alpha > 0: Pareto (Lomax); k -> 0 with alpha*k = lam: exponential.
S = lambda v, k, a: (1 + k * v) ** (-a)
cases = [(F(-1, 2), -1), (F(-1, 3), -2), (F(1, 2), 3), (F(2), 2), (F(1, 3), 4)]
pts = [F(0), F(1, 5), F(1, 3), F(1, 2), F(3, 4), F(1)]
for k, a in cases:
    for t in pts:
        for u in pts:
            if 1 + k * circ(t, u, k) <= 0 or 1 + k * t <= 0 or 1 + k * u <= 0:
                continue  # past the top of the uniform's range
            # 1. memoryless through the dial: P(V > t ∘ₖ u | V > t) = P(V > u)
            assert S(circ(t, u, k), k, a) / S(t, k, a) == S(u, k, a)
    # 2. information rent (1-F)/f = (1 + k v)/(a k) is a straight line in v, slope 1/a
    # 3. Myerson's virtual value phi(v) = v - (1 + k v)/(a k); optimal reserve where phi = 0
    if a != 1:
        r = 1 / (k * (a - 1))
        assert r - (1 + k * r) / (a * k) == 0
        # and r maximises the one-bidder revenue p*S(p): the derivative's numerator (1 + k p) - a k p vanishes
        assert (1 + k * r) - a * k * r == 0
        print(f"k = {k}, alpha = {a}: reserve = {r}")
print("all checks pass")

import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
from PIL import Image
def save_small(fig, path, **kw):
    buf = io.BytesIO(); fig.savefig(buf, format="png", **kw)
    Image.open(buf).convert("RGB").quantize(256).save(path, optimize=True)
import math
fig, ax = plt.subplots(1, 2, figsize=(11, 4.2))
xs = [i / 100 for i in range(0, 401)]
law = [(-0.5, -1, "tab:green", "uniform (k = −1/2)"), (0.0, None, "tab:blue", "exponential (k = 0)"), (0.5, 3, "tab:red", "Pareto (k = 1/2, α = 3)")]
def surv(v, k, a, lam=1.0):
    if k == 0: return math.exp(-lam * v)
    b = 1 + k * v
    return 0.0 if b <= 0 else b ** (-a)
for k, a, c, lab in law:
    ax[0].plot(xs, [surv(v, k, a) for v in xs], color=c, label=lab)
    if k == 0: r = 1.0
    else: r = 1 / (k * (a - 1))
    ax[0].plot([r], [surv(r, k, a)], "o", color=c)
ax[0].set_title("One dial, three textbook secret-value laws\n(dots: the seller's best reserve price)", fontsize=10)
ax[0].set_xlabel("value v"); ax[0].set_ylabel("chance the secret value is above v"); ax[0].legend(fontsize=8)
k, a, t = 0.5, 3, 1.0
ax[1].plot(xs, [surv(u, k, a) for u in xs], color="tab:red", lw=4, alpha=0.35, label="fresh bidder: P(V > u)")
ax[1].plot(xs, [surv(t + u + k * t * u, k, a) / surv(t, k, a) for u in xs], "k--", label=f"bidder still in at price {t:g},\nmeasured on the dial: P(V > t ∘ₖ u | V > t)")
ax[1].plot(xs, [surv(t + u, k, a) / surv(t, k, a) for u in xs], ":", color="0.5", label="same bidder, measured by plain +")
ax[1].set_title("The dial forgets the price already passed\n(Pareto k = 1/2, α = 3)", fontsize=10)
ax[1].set_xlabel("u, how far above the price"); ax[1].legend(fontsize=8)
fig.tight_layout(); save_small(fig, "secret_values_dial.png", dpi=110)
