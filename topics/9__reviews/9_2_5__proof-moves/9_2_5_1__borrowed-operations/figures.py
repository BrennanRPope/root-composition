"""Picture for 9.2.5.1, operations borrowed for Root Composition Language. Run: python3 figures.py (needs matplotlib).

borrowed.png: three columns, one per source (functional languages, SQL, shader languages). Each box is one
operation, with the proof move or Root Composition step it lines up with underneath. Colour says where it stands:
green, already here (a move on page 9.2.5 or a library page); orange, a candidate that might shorten proofs; grey, no proof gain expected (none since Dec 10: Brennan kept the three as candidates).
The table on the page is the source of truth; this picture only lays it out.
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
OUT.mkdir(exist_ok=True)

HAVE, TRY, NONE = "have", "try", "none"
COL = {HAVE: "#cfe8cf", TRY: "#f9d9a8", NONE: "#e3e3e3"}

COLUMNS = [
    ("Functional languages", [
        ("map", "carry", HAVE),
        ("fold / reduce", "big composition over a list", TRY),
        ("fold–map fusion", "carry for n elements at once", TRY),
        ("scan (running fold)", "running turn for the comparison", TRY),
        ("zipWith", "two helices, point by point", TRY),
        ("iterate", "climb", HAVE),
        ("fix (fixed point)", "the wall −1/k (proved in 0.7), as a move", TRY),
        ("proof as a value", "certificate row", HAVE),
        ("type classes", "one proof for every number system", HAVE),
        ("lazy streams", "unroll: a chain read on demand", TRY),
    ]),
    ("SQL and relational algebra", [
        ("view", "lift, turn, apply (translations)", HAVE),
        ("join", "compose", HAVE),
        ("optimiser rewrites", "regroup, swap, collapse, constructive_ac", HAVE),
        ("recursive query", "climb, flatten", HAVE),
        ("GROUP BY", "layers of the expansion (dial_three)", TRY),
        ("window SUM", "same as scan", TRY),
        ("CHECK constraint", "a property every join keeps", TRY),
        ("interval rows", "\"for all p\" as finitely many rows", TRY),
        ("UNION / EXCEPT", "the cube, inclusion–exclusion", HAVE),
        ("NULL", "decline: no junk values", TRY),
    ]),
    ("Shader languages (GLSL, HLSL)", [
        ("affine matrix", "lift: y = mx + b as a 2×2 matrix", HAVE),
        ("matrix chaining", "carry, then one baked line", HAVE),
        ("inverse", "shrink", HAVE),
        ("rotate", "turn on the complex dial", HAVE),
        ("homogeneous coords", "divide once, at the end", TRY),
        ("cross product", "swap across dials: the order gap", TRY),
        ("clamp / saturate", "same as CHECK (stay in [0, 1])", TRY),
        ("slerp", "fractional climb on the helix", TRY),
        ("dFdx / dFdy", "dual numbers, jets", HAVE),
        ("swizzle", "swizzle: swap the parts (mirror in y = x)", TRY),
    ]),
]

def borrowed():
    fig, ax = plt.subplots(figsize=(14, 9.2))
    ax.set_xlim(0, 3); ax.set_ylim(0, 11.4); ax.axis("off")
    for c, (title, rows) in enumerate(COLUMNS):
        ax.text(c + 0.5, 11.05, title, ha="center", va="center", fontsize=13, weight="bold")
        for r, (name, move, kind) in enumerate(rows):
            y = 10.2 - r * 1.0
            ax.add_patch(FancyBboxPatch((c + 0.04, y - 0.4), 0.92, 0.8, boxstyle="round,pad=0.01,rounding_size=0.06",
                                        fc=COL[kind], ec="0.45", lw=0.8))
            ax.text(c + 0.5, y + 0.14, name, ha="center", va="center", fontsize=11, weight="bold")
            ax.text(c + 0.5, y - 0.18, "→ " + move, ha="center", va="center", fontsize=9.2, color="0.15")
    for i, (kind, lab) in enumerate(((HAVE, "already here: a move or a library page"),
                                     (TRY, "candidate: might shorten proofs"),
                                     (NONE, "no proof gain expected"))):
        x = 0.25 + i * 0.95
        ax.add_patch(FancyBboxPatch((x, 0.05), 0.12, 0.3, boxstyle="round,pad=0.01", fc=COL[kind], ec="0.45", lw=0.8))
        ax.text(x + 0.16, 0.2, lab, va="center", fontsize=10.5)
    fig.suptitle("Operations borrowed from applied languages, and the proof move each lines up with", fontsize=14)
    fig.tight_layout()
    fig.savefig(OUT / "borrowed.png", dpi=130)
    plt.close(fig)

if __name__ == "__main__":
    borrowed()
    print("wrote", OUT / "borrowed.png")
