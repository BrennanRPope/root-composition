"""Math axioms and named pieces, one job each: what holds up each math core result.
Left: the pieces (axioms in blue, witnesses and theorem inputs in green, cited facts and libraries in orange,
physics pieces in grey). Right: the math core results (headings 2.1 to 2.5 of AXIOMS.md).
Lines: the proof or reading uses the piece. Since Dec 17, 2026 (Brennan: "Split it") the physics pieces hold up the
separate reading "Number systems in physics" (C144), which leans on 2.3, not 2.3 itself."""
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


AX, WI, CI, PH = "#4a7bd0", "#3a9a5b", "#e08a2c", "#8a8a8a"
pieces = [  # (label, colour, results it holds up, results that only list it)
    ("1a collections", AX, [0, 1, 2, 3, 4], []),
    ("1b combining  (shares 'one from each' with 1c)", AX, [0, 1, 2, 3, 4], []),
    ("1c kinds of pairing", AX, [0, 1, 2, 3, 4], []),
    ("the join's four maps  (witnesses; space's, in the reading)", WI, [2, 5], []),
    ("a map that keeps products  (theorem input)", WI, [4], []),
    ("Mathlib finite sets  (2 corollaries)", CI, [3], []),
    ("Mathlib measures  (1 corollary, a limit)", CI, [3], []),
    ("real integrals, complex powers  (checked)", CI, [4], []),
    ("a full cycle for every prime  (cited)", CI, [4], []),
    ("axiom 6, a pull is a meeting  (flagged)", PH, [5], []),
    ("speeds, jets, the light wall  (C10, C33, C114)", PH, [5], []),
]
results = ["2.1 the lift", "2.2 lines y = mx + b", "2.3 number systems", "2.4 sets", "2.5 Fourier",
           "number systems in physics\n(C144, a reading of 2.3)"]
heading = ["3", "3", "3", "3, plus Mathlib\nin 3 corollaries", "3 + 1 input;\n+3 cited or checked",
           "2.3's 3, plus 5\nphysics supports"]
n = len(pieces)
fig, ax = plt.subplots(figsize=(11, 6.4))
ys = [n - 1 - i for i in range(n)]
ry = [n - 1 - (i + 0.5) * n / len(results) for i in range(len(results))]
for i, (lab, col, used, listed) in enumerate(pieces):
    ax.text(3.0, ys[i], lab, ha="right", va="center", fontsize=9,
            bbox=dict(boxstyle="round,pad=0.25", fc=col, ec="none", alpha=0.25))
    for r in used:
        ax.plot([3.05, 6.4], [ys[i], ry[r]], color=col, lw=0.9, alpha=0.6)
for r, lab in enumerate(results):
    ax.text(6.5, ry[r], f"{lab}\n({heading[r]})", ha="left", va="center", fontsize=10, weight="bold")
# the reading leans on 2.3
ax.annotate("", xy=(6.35, ry[5] + 0.3), xytext=(6.35, ry[2] - 0.3),
            arrowprops=dict(arrowstyle="->", color="k", lw=0.8, ls=":"))
# the axiom-1 chain as one bracket
lo, hi = ys[2] - 0.3, ys[0] + 0.3
ax.plot([-1.95, -2.05, -2.05, -1.95], [hi, hi, lo, lo], color="k", lw=1)
ax.text(-2.15, (lo + hi) / 2, "axiom 1:\none chain,\nlinks easy\nto see", ha="right", va="center", fontsize=8,
        style="italic")
ax.set_xlim(-4.6, 9.2)
ax.set_ylim(-1, n)
ax.axis("off")
ax.set_title("Math pieces, one job each: blue axioms, green witnesses and theorem inputs, orange cited or library,\n"
             "grey physics. The physics pieces hold up only the reading of 2.3, split off Dec 17, 2026.",
             fontsize=10)
save_small(fig, "one_job_each_math.png", dpi=110, bbox_inches="tight")
