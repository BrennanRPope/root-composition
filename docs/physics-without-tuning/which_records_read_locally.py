"""Figure for docs/PHYSICS-WITHOUT-TUNING.md: which records pass local reading once sets of three may carry parts.

A d-state cell's record has one tally per state, n2 parts per pair of states and n3 parts per set of three. Local
reading at every size leaves exactly three records (Lean: EIPi.local_reading_with_triples_iff): (0, 0) tallies with
count d, (2, 0) complex with count d^2, and (6, 6) with count d^3. Real values (1, 0) hide a record. The plot shows,
for a 2-state cell and a 3-state cell read as a 6-state pair, the joint count against the product of the cells'
counts. Saved as a 256-colour palette PNG (the repo's figure rule). Run: python3 which_records_read_locally.py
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


def count(n2, n3, d):
    """Parameter count d + n2*C(d,2) + n3*C(d,3)."""
    return d + n2 * d * (d - 1) // 2 + n3 * d * (d - 1) * (d - 2) // 6


records = [("tallies\n(0, 0)", 0, 0, "#4c9a2a"), ("real\n(1, 0)", 1, 0, "#c0392b"),
           ("complex\n(2, 0)", 2, 0, "#4c9a2a"), ("quaternion\n(4, 0)", 4, 0, "#c0392b"),
           ("triples\n(6, 6)", 6, 6, "#4c9a2a")]
fig, (ax, bx) = plt.subplots(1, 2, figsize=(11, 4.6), gridspec_kw={"width_ratios": [1.25, 1]})
xs = range(len(records))
joint = [count(a, b, 6) for _, a, b, _ in records]
prod = [count(a, b, 2) * count(a, b, 3) for _, a, b, _ in records]
ax.bar([x - 0.2 for x in xs], joint, 0.38, color=[r[3] for r in records], label="joint record of the pair")
ax.bar([x + 0.2 for x in xs], prod, 0.38, color="white", edgecolor="black", hatch="//",
       label="products of the cells' reads")
for x, j, p in zip(xs, joint, prod):
    ax.text(x, max(j, p) + 4, "fits" if j == p else ("hides" if j > p else "no room"), ha="center", fontsize=10)
ax.set_xticks(list(xs), [r[0] for r in records])
ax.set_ylabel("number of parts")
ax.set_title("A 2-state cell with a 3-state cell: who reads locally?", fontsize=11)
ax.legend(loc="upper left", fontsize=9)
ax.set_ylim(0, 250)

bx.axis("off")
bx.set_xlim(0, 1)
bx.set_ylim(0, 1)
bx.text(0.5, 0.93, "What each record writes for a 3-state cell", ha="center", fontsize=11)
rows = [("one entry per state", "d", 0.75), ("+ one entry per pair", "d²", 0.5), ("+ one per set of three", "d³", 0.25)]
for text, c, y in rows:
    bx.text(0.05, y, text, fontsize=10.5, va="center")
    bx.text(0.80, y, "count " + c, fontsize=10.5, va="center")
for i, y in enumerate((0.75, 0.5, 0.25)):
    for j in range(3):
        bx.plot(0.55 + 0.05 * j, y, "o", color="black" if j <= i else "#cccccc", ms=7)
bx.text(0.5, 0.07, "Local reading allows all three. Pairs only is a separate reading.", ha="center", fontsize=10,
        style="italic")
fig.tight_layout()
save_small(fig, "which_records_read_locally.png", dpi=110)
print("wrote which_records_read_locally.png")
