"""Figure for docs/PHYSICS-WITHOUT-TUNING.md: the local-reading gap, one parabola in n.

Joint count minus the product of local counts, for an x-state cell and a y-state cell whose values have n
fraction parts per entry, is x*y*(x-1)*(y-1)*n*(2-n)/4 (Lean: EIPi.local_reading_gap). Saved as a
256-colour palette PNG (the repo's figure rule). Run: python3 local_reading.py
"""
import io
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from PIL import Image


def save_small(fig, path, **kw):
    """Save a figure as a 256-colour palette PNG (the repo's figure rule)."""
    buf = io.BytesIO()
    fig.savefig(buf, format="png", **kw)
    Image.open(buf).convert("RGB").quantize(256).save(path, optimize=True)


def count(n, d):
    return d + n * d * (d - 1) // 2


kinds = [(0, "plain tallies", "#777777"), (1, "real", "#d62728"), (2, "complex", "#2ca02c"),
         (4, "quaternion", "#1f77b4")]

fig, (a, b) = plt.subplots(1, 2, figsize=(11, 4.4))
ns = [i / 50 for i in range(-25, 226)]
a.plot(ns, [n * (2 - n) for n in ns], color="black", lw=1.5)
a.axhline(0, color="#999999", lw=0.8)
for n, name, c in kinds:
    a.plot([n], [n * (2 - n)], "o", color=c, ms=10)
    a.annotate(name, (n, n * (2 - n)), textcoords="offset points", xytext={0: (8, 8), 1: (-34, 8), 2: (8, 8), 4: (-78, -4)}[n], color=c)
a.text(1, -2.2, "a record the local reads\ncan't see", ha="center", color="#d62728", fontsize=9)
a.text(3.1, -4.2, "local reads with no room\nin the joint record", ha="center", color="#1f77b4", fontsize=9)
a.set_xlabel("n, fraction parts per entry")
a.set_ylabel("n(2 - n): sign of joint - product of local")
a.set_title("One parabola for every size: zero only at n = 0 and n = 2")
a.set_ylim(-9, 2)

x = range(len(kinds))
joint = [count(n, 4) for n, _, _ in kinds]
prod = [count(n, 2) ** 2 for n, _, _ in kinds]
b.bar([i - 0.2 for i in x], joint, 0.4, color=[c for *_, c in kinds], label="joint record of two cells")
b.bar([i + 0.2 for i in x], prod, 0.4, color="white", edgecolor=[c for *_, c in kinds], hatch="//",
      label="products of local reads")
for i, (j, p) in enumerate(zip(joint, prod)):
    b.text(i - 0.2, j + 0.6, str(j), ha="center", fontsize=9)
    b.text(i + 0.2, p + 0.6, str(p), ha="center", fontsize=9)
b.set_xticks(list(x), [k[1] for k in kinds])
b.set_ylabel("number of fraction coordinates")
b.set_title("Two cells of two states each")
b.legend(loc="upper left", fontsize=9)
fig.tight_layout()
save_small(fig, "local_reading.png", dpi=110)
