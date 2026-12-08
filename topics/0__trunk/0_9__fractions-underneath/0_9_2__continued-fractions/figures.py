#!/usr/bin/env python3
"""Pictures for 0.9.2, continued fractions. Our own drawings, matplotlib only. Run from this folder after checks.py
(it reads results.json)."""
import json, math
from fractions import Fraction as F
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

R = json.load(open("results.json"))
BLUE, ORANGE, GREEN, PURPLE, RED, GREY = "#2b7bba", "#e08a1e", "#3a9e4f", "#a04ca0", "#c0392b", "#888888"
COLS = [BLUE, ORANGE, GREEN, PURPLE]

# ---------- 1. the geometry: cut squares from a rectangle
def squares(ax, W, H, depth, title, label_terms=True):
    x0, y0, w, h = 0.0, 0.0, float(W), float(H)
    terms = []
    for level in range(depth):
        if h <= 1e-9 or w <= 1e-9: break
        horiz = w >= h
        side = h if horiz else w
        n = int(math.floor((w if horiz else h) / side + 1e-9))
        terms.append(n)
        for i in range(n):
            xx, yy = (x0 + i * side, y0) if horiz else (x0, y0 + i * side)
            ax.add_patch(Rectangle((xx, yy), side, side, facecolor=COLS[level % 4], alpha=0.32, edgecolor="black", lw=1))
        if side > 0.06 * max(W, H):
            cx, cy = (x0 + side / 2, y0 + side / 2)
            ax.text(cx, cy, f"term {level}\n{n} square{'s' if n > 1 else ''}", ha="center", va="center",
                    fontsize=9 if side > 0.25 * max(W, H) else 7)
        if horiz: x0 += n * side; w -= n * side
        else: y0 += n * side; h -= n * side
    ax.add_patch(Rectangle((0, 0), W, H, fill=False, lw=2))
    ax.set_xlim(-0.02 * W, 1.02 * W); ax.set_ylim(-0.04 * H, 1.04 * H); ax.set_aspect("equal"); ax.axis("off")
    ax.set_title(title, fontsize=11.5)
    return terms

fig, (ax, bx) = plt.subplots(1, 2, figsize=(13, 5.2), gridspec_kw={"width_ratios": [1.45, 1]})
t = squares(ax, 30, 13, 6, "30 by 13: cut the biggest squares you can, then again in what is left\n"
            "2 squares, then 3, then 4, and nothing is left: 30/13 = [2; 3, 4]")
bx_t = squares(bx, math.sqrt(2), 1, 7, "√2 by 1: one square, then 2, then 2, then 2 ...\n"
               "what is left is always the same shape again: √2 = [1; 2, 2, 2, ...]")
bx.annotate("this leftover is the same shape as the\nwhole orange strip, turned: so 2 again, forever",
            xy=(1.0 + 0.5 * (math.sqrt(2) - 1), 0.9), xytext=(0.7, -0.16),
            fontsize=9, arrowprops=dict(arrowstyle="->", color=RED), color=RED, ha="center", annotation_clip=False)
ax.annotate("term 2: 4 squares", xy=(28.5, 12.5), xytext=(24, -1.6), fontsize=9, ha="center",
            arrowprops=dict(arrowstyle="->"), annotation_clip=False)
fig.suptitle("A continued fraction is a count of squares: a fraction runs out, a square root repeats", fontsize=13)
fig.tight_layout(); fig.savefig("figures/1-squares.png", dpi=130); plt.close(fig)

# ---------- 2. comparing: each term picks a slot, and the slots run backwards every other step
fig, (ax, bx) = plt.subplots(1, 2, figsize=(13, 5.2))
# left: slots for the second term on [2, 3]
for a1 in range(1, 8):
    lo, hi = 2 + F(1, a1 + 1), 2 + F(1, a1)
    ax.add_patch(Rectangle((float(lo), 0.55), float(hi - lo), 0.35, facecolor=COLS[a1 % 4], alpha=0.35, edgecolor="black"))
    if hi - lo > 0.03: ax.text(float(lo + hi) / 2, 0.72, f"[2; {a1}, ...]", ha="center", va="center", fontsize=8.5, rotation=90 if a1 > 2 else 0)
for a0 in (2,):
    ax.add_patch(Rectangle((a0, 0.1), 1, 0.3, facecolor=GREY, alpha=0.25, edgecolor="black"))
    ax.text(a0 + 0.5, 0.25, "first term 2: every number from 2 up to 3", ha="center", va="center", fontsize=9)
ax.annotate("", xy=(2.08, 1.02), xytext=(2.92, 1.02), arrowprops=dict(arrowstyle="->", lw=2, color=RED))
ax.text(2.5, 1.07, "second term bigger → number smaller", ha="center", color=RED, fontsize=10)
ax.set_xlim(1.95, 3.05); ax.set_ylim(0, 1.2); ax.set_yticks([]); ax.set_xlabel("the number")
ax.set_title("Why every other term flips: a + 1/x gets smaller as x grows", fontsize=11.5)
# right: convergents of sqrt 2 zigzag
ts = [1] + [2] * 11
p0, q0, p1, q1 = 1, 0, 1, 1; conv = [F(1)]
for tt in ts[1:]:
    p0, q0, p1, q1 = p1, q1, tt * p1 + p0, tt * q1 + q0; conv.append(F(p1, q1))
s2 = math.sqrt(2)
err = [float(c) - s2 for c in conv]
n = range(len(err))
bx.axhline(0, color="black", lw=1)
bx.bar(n, [abs(e) if e > 0 else -abs(e) for e in err], color=[GREEN if e > 0 else BLUE for e in err], alpha=0.6)
bx.set_yscale("symlog", linthresh=1e-6)
for i, c in list(enumerate(conv))[:6]:
    bx.text(i, err[i] * (1.6 if err[i] > 0 else 1.6), f"{c.numerator}/{c.denominator}", ha="center",
            va="bottom" if err[i] > 0 else "top", fontsize=8.5)
bx.set_xlabel("terms kept after the first, from [1; 2, 2, 2, ...]"); bx.set_ylabel("stopped value − √2 (log scale both ways)")
bx.set_title("Cutting √2 short: below, above, below, above ...\nand each step much closer", fontsize=11.5)
fig.tight_layout(); fig.savefig("figures/2-comparing.png", dpi=130); plt.close(fig)

# ---------- 3. composing: terms in, terms out; which results repeat
fig, (ax, bx) = plt.subplots(1, 2, figsize=(13.5, 5.6), gridspec_kw={"width_ratios": [1, 1.35]})
show = [("sqrt2 o1 sqrt2", "√2 ∘₁ √2 = 2 + 2√2", "same class: repeats"),
        ("1/3 o1 sqrt2", "1/3 ∘₁ √2", "fraction with a root: repeats"),
        ("(1+sqrt3) o2 (2-sqrt3)", "(1+√3) ∘₂ (2−√3)", "same class, dial 2: repeats"),
        ("(-1+sqrt2) o1 (-1+sqrt3)", "(−1+√2) ∘₁ (−1+√3) = −1 + √6", "pure-root slopes: classes 2 × 3 = 6, repeats"),
        ("sqrt2 o1 sqrt3", "√2 ∘₁ √3 = √2 + √3 + √6", "different classes: no repeat found")]
N = 26
for row, (key, lab, note) in enumerate(show):
    z = R["streams"][key][:N]
    y = len(show) - 1 - row
    rep = "no repeat" not in note
    for i, v in enumerate(z):
        bx.add_patch(Rectangle((i, y), 0.95, 0.8, facecolor=(GREEN if rep else ORANGE), alpha=min(0.15 + 0.12 * math.log2(1 + abs(v)), 0.9), edgecolor="white"))
        bx.text(i + 0.47, y + 0.4, str(v), ha="center", va="center", fontsize=7.5 if v < 100 else 5.5)
    bx.text(-0.4, y + 0.4, lab, ha="right", va="center", fontsize=9)
    bx.text(N + 0.3, y + 0.4, note, ha="left", va="center", fontsize=8.5, color=GREEN if rep else ORANGE)
bx.set_xlim(-11, N + 11); bx.set_ylim(-0.3, len(show)); bx.axis("off")
bx.set_title("The first 26 terms of five results, written by the stream", fontsize=11.5)
# left: the stream's progress for sqrt2 o1 sqrt3, replayed from checks.py's algorithm
import importlib.util, io, contextlib
spec = importlib.util.spec_from_file_location("chk", "checks.py")
src = open("checks.py").read().split('print("\\nE.')[0]
g = {}
with contextlib.redirect_stdout(io.StringIO()): exec(src, g)
exec(open("checks.py").read().split("# ---------- E. Gosper's two-variable stream")[1].split('print("\\nE.')[0], g)
log = []
g["gosper"](1, g["Stream"](g["q2_terms"](g["Q2"](0, 1, 2))), g["Stream"](g["q2_terms"](g["Q2"](0, 1, 3))), n_out=30, log=log)
xs, ys, outs = [], [], []; o = 0
for kind, xi, yi, u in log:
    if kind == "out": o += 1
    xs.append(xi + yi); outs.append(o)
ax.step(xs, outs, where="post", color=PURPLE, lw=2)
ax.plot([0, 90], [0, 30], ls="--", color=GREY, lw=1)
ax.text(62, 17, "about one term out\nfor every three in", color=GREY, fontsize=9)
ax.set_xlabel("terms read from √2 and √3 together"); ax.set_ylabel("terms of √2 ∘₁ √3 written")
ax.set_title("Composing as a stream: answer terms come out\nwhile input terms go in (Gosper's eight numbers)", fontsize=11.5)
ax.grid(alpha=0.3)
fig.tight_layout(); fig.savefig("figures/3-composing.png", dpi=130); plt.close(fig)

# ---------- 4. which step is easy in which notation
rows = ["write √2 exactly", "compare two numbers", "shift a ↦ 1 + a\n(value to slope)", "compose\n(multiply slopes)",
        "length of a typical\nfraction p/q, p, q ≤ 1000"]
cols = ["decimals", "fractions", "prime exponents (0.9.1)", "continued fractions (here)"]
G_, A_, R_ = "#bfe3c4", "#f6dfb4", "#f2c2bb"
cells = [
    [("never ends", R_), ("not a fraction", R_), ("not a fraction", R_), ("[1; 2, 2, 2, ...]\nrepeats: exact", G_)],
    [("digit by digit", G_), ("cross-multiply", A_), ("needs logarithms", R_), ("term by term,\nflip every other", G_)],
    [("easy", G_), ("(p + q)/q", G_), ("hard: refactor", R_), ("free: raise the\nfirst term", G_)],
    [("rounded", R_), ("exact arithmetic", G_), ("free: add arrows", G_), ("a stream of moves\non 8 numbers", A_)],
    [("1/3 never ends", R_), ("6.8 characters", G_), ("13.5", A_), (f"{R['cf_chars']:.1f}", R_)],
]
fig, ax = plt.subplots(figsize=(13, 5.4))
for i, row in enumerate(cells):
    for j, (txt, c) in enumerate(row):
        ax.add_patch(Rectangle((j, -i), 0.97, 0.92, facecolor=c, edgecolor="white"))
        ax.text(j + 0.485, -i + 0.46, txt, ha="center", va="center", fontsize=9.5)
    ax.text(-0.05, -i + 0.46, rows[i], ha="right", va="center", fontsize=10)
for j, c in enumerate(cols):
    ax.text(j + 0.485, 1.05, c, ha="center", va="center", fontsize=10.5, weight="bold")
ax.set_xlim(-1.6, 4.05); ax.set_ylim(-4.2, 1.3); ax.axis("off")
ax.set_title("No notation wins every step: continued fractions win the shift, comparing and roots; prime exponents win composing\n"
             "green easy · amber some work · red hard or impossible", fontsize=11.5)
fig.tight_layout(); fig.savefig("figures/4-which-notation.png", dpi=130); plt.close(fig)
print("wrote 4 figures")
