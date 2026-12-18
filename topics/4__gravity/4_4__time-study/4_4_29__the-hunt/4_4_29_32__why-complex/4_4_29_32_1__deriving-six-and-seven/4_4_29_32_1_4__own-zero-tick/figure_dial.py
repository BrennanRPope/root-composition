"""Round 12: axiom 6 on every dial. Left: on dial 2 the multiples of the step 1 are 0, 1, 4, 13, 40 (values, uneven)
while their counts are 0, 1, 2, 3, 4 (steps, even). Right: the gap a dial-k meeting d1 + d2 + k*d1*d2 shows between
{(1, 1), (0, 0)} and {(1, 0), (0, 1)} (same count and sums) when totals add values is k, zero only on dial 0; when
totals add steps the gap is 0 on every dial."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small

def multiple(k, g, n):
    a = 0
    for _ in range(n):
        a = a + g + k * a * g
    return a

fig, axes = plt.subplots(1, 2, figsize=(11, 4.2), gridspec_kw={"width_ratios": [1.4, 1]})
ax = axes[0]
vals = [multiple(2, 1, n) for n in range(5)]
ax.hlines(1, -1, 42, color="#bbbbbb"); ax.hlines(0, -1, 42, color="#bbbbbb")
for n, v in enumerate(vals):
    ax.plot(v, 1, "o", color="#d07a2a", ms=9); ax.text(v, 1.12, str(v), ha="center", color="#d07a2a")
    ax.plot(n * 10, 0, "o", color="#4a7bd0", ms=9); ax.text(n * 10, -0.25, str(n), ha="center", color="#4a7bd0")
    ax.plot([v, n * 10], [1, 0], color="#999999", lw=0.8, ls=":")
ax.text(-1, 1.35, "values on dial 2, step 1: uneven", color="#d07a2a")
ax.text(-1, -0.55, "steps (the dial's own count): even", color="#4a7bd0")
ax.set_ylim(-0.8, 1.6); ax.set_xlim(-2, 43); ax.axis("off")
ax.set_title("A step up and a step down are the same size only in steps", fontsize=10)
ax = axes[1]
ks = list(range(-3, 4))
ax.bar([k - 0.18 for k in ks], ks, width=0.36, color="#d07a2a", alpha=0.8, label="totals add values")
ax.bar([k + 0.18 for k in ks], [0] * len(ks), width=0.36, color="#4a7bd0", alpha=0.8, label="totals add steps")
ax.plot([k + 0.18 for k in ks], [0] * len(ks), "o", color="#4a7bd0", ms=5)
ax.axhline(0, color="#555555", lw=0.8)
ax.set_xticks(ks); ax.set_xlabel("dial k")
ax.set_ylabel("signal: total difference between two\ncollections with the same mix")
ax.legend(fontsize=9, loc="upper left")
ax.set_title("The dial-k meeting signals unless totals add steps", fontsize=10)
fig.tight_layout()
save_small(fig, "figures/every_dial.png", dpi=110)
print("wrote figures/every_dial.png")
