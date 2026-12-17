"""Physics axioms and named assumptions, one job each: what each feeds.
Left: the pieces (axioms in blue, named assumptions in green, measured sizes in grey, fits in orange).
Right: the results that use them. Bundles that did more than one job are drawn as a bracket of their parts."""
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


AX, NA, ME, FI = "#4a7bd0", "#3a9a5b", "#8a8a8a", "#e08a2c"
pieces = [  # (label, colour, bundle it came from or None)
    ("2b own zero (clock + rulers)", AX, None),
    ("2c own motion", AX, None),
    ("6 a pull is a meeting  (flagged)", AX, None),
    ("7b meetings group  (flagged)", AX, None),
    ("7c meetings lose nothing  (flagged)", AX, None),
    ("record is a square array", NA, "records are\nself-adjoint arrays"),
    ("record equals its mirror", NA, "records are\nself-adjoint arrays"),
    ("a meeting is of two", NA, None),
    ("nothing hidden  (proposed, held)", NA, None),
    ("field is a two-index array", NA, "the five-term\nfield equation"),
    ("pull is linear in the field", NA, "the five-term\nfield equation"),
    ("at most two slides", NA, "the five-term\nfield equation"),
    ("fair to sliding points", NA, None),
    ("energy and momentum kept", NA, None),
    ("energy has weight", NA, None),
    ("one energy floor for every size", NA, "every mass slows\nits clock alike"),
    ("antiparticle weighs the same", NA, "every mass slows\nits clock alike"),
    ("ħ (measured)", ME, "the sizes ħ and G"),
    ("G (measured)", ME, "the sizes ħ and G"),
    ("rope stiffness 8  (fit)", FI, "the rope's two\nstiffnesses"),
    ("rope stiffness 1/4  (fit)", FI, "the rope's two\nstiffnesses"),
]
results = ["complex values,\ncount d²", "γ = 1", "redshift", "one sign of mass", "the rope particle"]
uses = {
    0: [1], 1: [1], 3: [0], 4: [0], 5: [0], 6: [0], 7: [0],
    9: [1], 10: [1], 11: [1], 12: [1], 13: [1, 2], 14: [2, 3], 15: [3], 16: [3],
    17: [4], 18: [4], 19: [4], 20: [4], 2: [0],
}
n = len(pieces)
fig, ax = plt.subplots(figsize=(11, 8.6))
ys = [n - 1 - i for i in range(n)]
ry = [n - 1 - (i + 0.5) * n / len(results) for i in range(len(results))]
for i, (lab, col, _) in enumerate(pieces):
    ax.text(3.0, ys[i], lab, ha="right", va="center", fontsize=9,
            bbox=dict(boxstyle="round,pad=0.25", fc=col, ec="none", alpha=0.25))
    for r in uses.get(i, []):
        ax.plot([3.05, 6.4], [ys[i], ry[r]], color=col, lw=0.9, alpha=0.6)
count = [sum(r in v for v in uses.values()) for r in range(len(results))]
for r, lab in enumerate(results):
    ax.text(6.5, ry[r], f"{lab}\n({count[r]} under it)", ha="left", va="center", fontsize=10, weight="bold")
# brackets for split bundles
seen = {}
for i, (_, _, b) in enumerate(pieces):
    if b:
        seen.setdefault(b, []).append(ys[i])
for b, yy in seen.items():
    lo, hi = min(yy) - 0.3, max(yy) + 0.3
    ax.plot([-0.55, -0.65, -0.65, -0.55], [hi, hi, lo, lo], color="k", lw=1)
    ax.text(-0.75, (lo + hi) / 2, "split from\n" + b, ha="right", va="center", fontsize=8, style="italic")
ax.set_xlim(-3.4, 8.6)
ax.set_ylim(-1, n)
ax.axis("off")
ax.set_title("Physics pieces, one job each: blue axioms, green named assumptions, grey measured, orange fits.\n"
             "A bracket marks an old bundle now split into single-job parts. Lines: which result uses the piece.",
             fontsize=10)
save_small(fig, "one_job_each.png", dpi=110, bbox_inches="tight")
