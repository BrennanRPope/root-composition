"""Figure for page 9.2.5.4.48: B(a, b) as a number, the area under w^(a-1) (1 + w)^(-(a+b)) out to infinity.

Left: the height for (a, b) = (1/2, 1/2), with the halving shells near 0 and the doubling shells far out shaded
alternately; each shell holds at most a constant times 1/(k + 1) - 1/(k + 2), so the shells telescope.
Right: the area of each shell for a few (a, b), on a log scale: near 0 it depends only on a, far out only on b,
and both shrink by a fixed factor per shell (2^(-a) near 0, 2^(-b) far out), so the shells add up.
The printout compares the area with Γ(a)Γ(b)/Γ(a + b) (what stage 6c will prove), by midpoint sums of the
[0, 1] form x^(a-1)(1-x)^(b-1) at a, b ≥ 1, where it has no spike.
Run from this folder: python3 figures.py
"""
import io
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from PIL import Image


def save_small(fig, path, **kw):
    """Save a figure as a 256-colour palette PNG (the repo's figure rule)."""
    buf = io.BytesIO()
    fig.savefig(buf, format="png", **kw)
    Image.open(buf).convert("RGB").quantize(256).save(path, optimize=True)


def h(w, a, b):
    return w ** (a - 1) * (1 + w) ** (-(a + b))


def shell_area(x, y, a, b, n=4000):
    """Midpoint sum on [x, y] in the log variable (w = e^t), so wide shells are sampled evenly."""
    lx, ly = math.log(x), math.log(y)
    d = (ly - lx) / n
    return sum(h(math.exp(lx + (i + 0.5) * d), a, b) * math.exp(lx + (i + 0.5) * d) for i in range(n)) * d


fig, ax = plt.subplots(1, 2, figsize=(11, 4.4))
a, b = 0.5, 0.5
ws = [10 ** (i / 200) for i in range(-800, 801)]
ax[0].plot(ws, [h(w, a, b) for w in ws], color="#1f4e79")
for k in range(0, 8):
    for lo, hi in ((2.0 ** -(k + 2), 2.0 ** -(k + 1)), (2.0 ** (k + 1), 2.0 ** (k + 2))):
        seg = [w for w in ws if lo <= w <= hi]
        ax[0].fill_between(seg, [h(w, a, b) for w in seg], color="#c0504d" if k % 2 else "#9fb7cf", alpha=0.35)
lo, hi = 0.5, 2.0
seg = [w for w in ws if lo <= w <= hi]
ax[0].fill_between(seg, [h(w, a, b) for w in seg], color="#bbbbbb", alpha=0.5, label="step 0: from 1/2 to 2")
ax[0].set_xscale("log"); ax[0].set_yscale("log")
ax[0].set_xlabel("w"); ax[0].set_title("w^(a-1)(1+w)^(-(a+b)), a = b = 1/2: halving and doubling shells")
ax[0].legend(fontsize=8)
for (a, b), col in (((0.5, 0.5), "#1f4e79"), ((2.0, 0.5), "#c0504d"), ((0.5, 3.0), "#5f87b0")):
    ks = list(range(0, 12))
    near = [shell_area(2.0 ** -(k + 2), 2.0 ** -(k + 1), a, b) for k in ks]
    far = [shell_area(2.0 ** (k + 1), 2.0 ** (k + 2), a, b) for k in ks]
    ax[1].plot(ks, near, "o-", color=col, ms=3, label=f"a={a}, b={b}: near 0")
    ax[1].plot(ks, far, "s--", color=col, ms=3, label=f"a={a}, b={b}: far out")
ax[1].set_yscale("log"); ax[1].set_xlabel("shell k"); ax[1].set_title("Shell areas shrink by a fixed factor per shell")
ax[1].legend(fontsize=7, loc="lower left", ncol=2)
fig.tight_layout()
save_small(fig, "figures/beta-of-number.png", dpi=110)

for a, b in ((1.0, 1.0), (2.0, 3.0), (1.5, 2.5), (3.0, 1.25)):
    n = 200000
    s = sum(((i + 0.5) / n) ** (a - 1) * (1 - (i + 0.5) / n) ** (b - 1) for i in range(n)) / n
    print(f"a={a} b={b}: area = {s:.6f}   Γ(a)Γ(b)/Γ(a+b) = {math.gamma(a) * math.gamma(b) / math.gamma(a + b):.6f}")
for a, b in ((0.5, 0.5), (2.0, 0.5), (0.5, 3.0)):
    total = sum(shell_area(2.0 ** -(k + 2), 2.0 ** -(k + 1), a, b) + shell_area(2.0 ** (k + 1), 2.0 ** (k + 2), a, b)
                for k in range(60)) + shell_area(0.5, 2.0, a, b)
    print(f"a={a} b={b}: shells k < 60 plus step 0 = {total:.6f}   Γ(a)Γ(b)/Γ(a+b) = "
          f"{math.gamma(a) * math.gamma(b) / math.gamma(a + b):.6f}")
