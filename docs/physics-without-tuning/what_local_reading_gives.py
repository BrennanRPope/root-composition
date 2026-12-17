"""Figure for docs/PHYSICS-WITHOUT-TUNING.md: what "a pair is read locally" gives, and what it doesn't.

Its two halves are the two signs of the kind factor n(2 - n) (Lean: EIPi.local_reading_hides_iff,
EIPi.local_reading_lacks_room_iff): nothing hidden rules out real values, nothing lost is axiom 7c's job and rules
out n >= 3. Grouping (axiom 7b) is not reached: conjugation keeps every value, every count and every size and still
fails grouping (OneJointZero.conj_keeps, conj_mult, conj_not_idem). Saved as a 256-colour palette PNG (the repo's
figure rule). Run: python3 what_local_reading_gives.py
"""
import io
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch
from PIL import Image


def save_small(fig, path, **kw):
    """Save a figure as a 256-colour palette PNG (the repo's figure rule)."""
    buf = io.BytesIO()
    fig.savefig(buf, format="png", **kw)
    Image.open(buf).convert("RGB").quantize(256).save(path, optimize=True)


def box(ax, x, y, w, h, text, fc, ec="black", ls="-", fs=10.5):
    ax.add_patch(FancyBboxPatch((x - w / 2, y - h / 2), w, h, boxstyle="round,pad=0.02,rounding_size=0.03",
                                fc=fc, ec=ec, lw=1.3, ls=ls))
    ax.text(x, y, text, ha="center", va="center", fontsize=fs, wrap=True)


def arrow(ax, p, q, color="black", ls="-"):
    ax.add_patch(FancyArrowPatch(p, q, arrowstyle="-|>", mutation_scale=16, color=color, lw=1.6, ls=ls))


fig, (a, b) = plt.subplots(1, 2, figsize=(12, 5.2), gridspec_kw={"width_ratios": [1.65, 1]})
a.set_xlim(0, 1); a.set_ylim(0, 1); a.axis("off")
box(a, 0.5, 0.88, 0.5, 0.12, "a pair is read locally\n(the pair is fixed by its cells' reads)", "#eeeeee", fs=11.5)
box(a, 0.22, 0.6, 0.36, 0.14, "nothing hidden\nthe pair holds no more\nthan the reads fix", "#fbe3e3")
box(a, 0.78, 0.6, 0.36, 0.14, "nothing lost\nthe pair keeps every\nproduct of the reads", "#e1ecf8")
arrow(a, (0.42, 0.82), (0.28, 0.68)); arrow(a, (0.58, 0.82), (0.72, 0.68))
box(a, 0.22, 0.34, 0.36, 0.12, "rules out real values\n(n = 1 hides a record)", "white", ec="#d62728")
box(a, 0.78, 0.34, 0.36, 0.12, "axiom 7c's job, and rules\nout n ≥ 3 (quaternions)", "white", ec="#1f77b4")
arrow(a, (0.22, 0.53), (0.22, 0.4), "#d62728"); arrow(a, (0.78, 0.53), (0.78, 0.4), "#1f77b4")
box(a, 0.5, 0.1, 0.7, 0.12, "axiom 7b, meetings group: NOT reached\nconjugation passes both halves and fails grouping",
    "#fff6d6", ec="#b8860b", ls="--")
a.text(0.5, 0.215, "left over: tallies (n = 0) and complex (n = 2)", ha="center", fontsize=10, style="italic")
a.set_title("What local reading gives", fontsize=12.5)

# Right: conjugation as the witness. A cell's turn i and the record's turn -i.
b.set_aspect("equal"); b.set_xlim(-1.5, 1.5); b.set_ylim(-1.55, 1.75); b.axis("off")
t = [k * 2 * math.pi / 200 for k in range(201)]
b.plot([math.cos(s) for s in t], [math.sin(s) for s in t], color="#999999", lw=1)
b.annotate("", xy=(0, 1), xytext=(0, 0), arrowprops=dict(arrowstyle="-|>", color="#2ca02c", lw=2))
b.annotate("", xy=(0, -1), xytext=(0, 0), arrowprops=dict(arrowstyle="-|>", color="#b8860b", lw=2))
b.annotate("", xy=(1, 0), xytext=(0, 0), arrowprops=dict(arrowstyle="-|>", color="black", lw=1.2))
b.text(0.08, 1.08, "cell turns by i", color="#2ca02c", fontsize=10.5)
b.text(0.08, -1.22, "record turns by −i", color="#b8860b", fontsize=10.5)
b.text(1.05, 0.06, "1", fontsize=10)
b.text(0, 1.32, "Conjugation: keeps every value, size\nand count, multiplies, and fails grouping",
       ha="center", fontsize=10)
b.text(0, -1.52, "7b's real job: the record turns\nthe same way its cells do", ha="center", fontsize=10)
b.set_title("Why 7b is left over", fontsize=12.5)

fig.tight_layout()
save_small(fig, "what_local_reading_gives.png", dpi=110)
print("wrote what_local_reading_gives.png")
