"""3.3.3.4 figures. sr1 and sr2 and sr3 are diagrams; sr2's numbers come from results.json (run checks.py first)."""
import json, os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

here = os.path.dirname(os.path.abspath(__file__))
res = json.load(open(os.path.join(here, "results.json")))
INK, GREY, BLUE, ORANGE, AQUA, LINE = "#191919", "#666666", "#257de0", "#f47230", "#00b894", "#d9d9d9"
plt.rcParams.update({"font.size": 11, "text.color": INK, "axes.edgecolor": LINE, "axes.labelcolor": GREY,
                     "xtick.color": GREY, "ytick.color": GREY})


def box(a, x, y, w, h, s, fc="#f2f2f2", ec=LINE, size=10.5, color=INK, ls="-"):
    a.add_patch(FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.02,rounding_size=0.08", fc=fc, ec=ec, lw=1.4, ls=ls))
    a.text(x + w / 2, y + h / 2, s, ha="center", va="center", fontsize=size, color=color)


# sr1: the test
fig, ax = plt.subplots(1, 3, figsize=(13, 4.6), gridspec_kw={"width_ratios": [1.15, 1, 1]})
a = ax[0]
a.plot([0, -2.2], [0, 2.4], color=GREY, lw=1.2, ls="--"); a.plot([0, 2.2], [0, 2.4], color=GREY, lw=1.2, ls="--")
a.plot([-1.7, 0, 1.7], [2.5, 0.25, 2.5], color=AQUA, lw=3, solid_capstyle="round", solid_joinstyle="round")
a.plot([0], [0.25], "o", ms=9, color=AQUA)
for x, n in ((-1.7, "A"), (1.7, "B")):
    a.plot([x], [2.5], "o", ms=13, color=BLUE if n == "A" else ORANGE)
    a.text(x, 2.85, f"read at {n}", ha="center", color=INK)
a.plot([-2.4, 2.4], [2.15, 2.85], color=GREY, lw=1); a.plot([-2.4, 2.4], [2.85, 2.15], color=GREY, lw=1)
a.text(2.45, 3.12, "one observer's now", fontsize=9, color=GREY, ha="right"); a.text(2.75, 1.93, "another's now", fontsize=9, color=GREY, ha="right"); a.text(1.62, 1.45, "light", fontsize=9, color=GREY)
a.text(0, -0.25, "one pair, made here", ha="center", color=GREY, fontsize=10)
a.set_title("1. Two readings no message can join", fontsize=12)
a.set_xlim(-2.6, 2.8); a.set_ylim(-0.5, 3.6)
for a, (p, q), t in ((ax[1], ("A", "B"), "2. Write A's reading first"), (ax[2], ("B", "A"), "3. Same log, B's first")):
    box(a, 0.3, 0.2, 3.4, 0.7, "everything written earlier")
    box(a, 0.3, 1.15, 3.4, 0.8, f"{p}: its setting, its value", fc="#e5f0fc" if p == "A" else "#fdeadf", ec=BLUE if p == "A" else ORANGE)
    box(a, 0.3, 2.2, 3.4, 0.8, f"{q}: its setting, its value", fc="#e5f0fc" if q == "A" else "#fdeadf", ec=BLUE if q == "A" else ORANGE)
    a.annotate("", xy=(4.0, 2.6), xytext=(4.0, 1.5), arrowprops=dict(arrowstyle="->", color=GREY, lw=1.4, connectionstyle="arc3,rad=0.5"))
    a.text(4.42, 2.05, "can\nread", fontsize=9, color=GREY, va="center")
    a.set_title(t, fontsize=12); a.set_xlim(0, 5); a.set_ylim(-0.5, 3.6)
for a in ax: a.axis("off")
fig.tight_layout(); save_small(fig, os.path.join(here, "figures/sr1_the_test.png"), dpi=130); plt.close(fig)

# sr2: the least share of values that must change
fig, a = plt.subplots(figsize=(8.6, 4.8))
r8 = 8 ** 0.5
a.fill_between([2, 4], [0, 25], color=BLUE, alpha=0.10, lw=0)
a.plot([1.5, 2, 4], [0, 0, 25], color=BLUE, lw=2)
a.axvline(r8, color=GREY, lw=1, ls="--")
a.text(r8 + 0.03, 36.4, "2√2, the half turn's cap", color=GREY, fontsize=9.5)
a.text(3.32, 7.0, "no fixed log can be\nin the shaded part", color=INK, fontsize=10)
floor = (r8 - 2) / 8 * 100
for x, y, s, dx, dy, c in ((2, 0, "order never matters:\nBell's 2", -0.05, 2.0, BLUE), (r8, floor, f"at 2√2: at least {floor:.1f}%", -0.04, 1.6, BLUE),
                        (r8, 100 * res["hidden_changed"], f"the simplest hidden-order log: {100 * res['hidden_changed']:.0f}%", -0.04, 0.6, ORANGE)):
    a.plot([x], [y], "o", ms=9, color=c, mec="white", mew=2, zorder=5)
    a.text(x + dx, y + dy, s, ha="right", fontsize=10)
a.set_xlim(1.5, 4); a.set_ylim(-1, 39)
a.set_xlabel("score over the four setting pairs"); a.set_ylabel("values changed by the swap (%)")
a.grid(axis="y", color="#eeeeee"); a.set_axisbelow(True)
for s in ("top", "right"): a.spines[s].set_visible(False)
a.set_title("The higher the score, the more values must depend on the order", fontsize=12, loc="left")
fig.tight_layout(); save_small(fig, os.path.join(here, "figures/sr2_least_changes.png"), dpi=130); plt.close(fig)

# sr3: the four ways out
fig, ax = plt.subplots(1, 4, figsize=(14, 4.7))
def frame(a, t, price):
    a.set_title(t, fontsize=11.5); a.text(2, -0.62, price, ha="center", va="top", fontsize=9.8, color=INK)
    a.set_xlim(-0.1, 4.1); a.set_ylim(-1.75, 3.2); a.axis("off")
L, O = "#e5f0fc", "#fdeadf"
a = ax[0]; frame(a, "A hidden order", "Price: an order that is real\nand that nobody can read")
box(a, 0, 0, 1.7, 0.7, "A's reading", L, BLUE); box(a, 2.3, 1.7, 1.7, 0.7, "B's reading", O, ORANGE)
a.annotate("", xy=(2.75, 1.6), xytext=(1.2, 0.8), arrowprops=dict(arrowstyle="->", color=INK, lw=2)); a.text(1.2, 1.4, "first, but\nunseen", fontsize=9.5, color=GREY, ha="center")
a = ax[1]; frame(a, "One entry for the pair", "Price: the first reader has no value\nuntil the far end is read")
box(a, 0, 1.5, 4, 1.1, "both settings, both values", "#e2f7f2", AQUA)
box(a, 0, 0, 1.7, 0.7, "A: no value yet", "white", BLUE, 9.5, GREY, "--"); box(a, 2.3, 0, 1.7, 0.7, "B's reading", O, ORANGE)
for x in (0.85, 3.15): a.annotate("", xy=(x, 1.45), xytext=(x, 0.78), arrowprops=dict(arrowstyle="->", color=INK, lw=1.6))
a = ax[2]; frame(a, "Settings already in the log", "Price: every later choice is foretold;\nthe log's typical start does not do it")
box(a, 0, 0, 4, 0.7, "earlier log, knowing both choices"); box(a, 0, 1.7, 1.7, 0.7, "A's reading", L, BLUE); box(a, 2.3, 1.7, 1.7, 0.7, "B's reading", O, ORANGE)
for x in (0.85, 3.15): a.annotate("", xy=(x, 1.62), xytext=(x, 0.78), arrowprops=dict(arrowstyle="->", color=INK, lw=1.6))
a = ax[3]; frame(a, "Values from outside", "Price: chance, and one birth\nshared by two far places")
box(a, 0, 0, 1.7, 0.7, "A's reading", L, BLUE); box(a, 2.3, 0, 1.7, 0.7, "B's reading", O, ORANGE)
a.text(2, 2.55, "outside the log", ha="center", fontsize=10, color=GREY)
for x in (0.85, 3.15): a.annotate("", xy=(x, 0.8), xytext=(2, 2.4), arrowprops=dict(arrowstyle="->", color=INK, lw=1.6))
fig.tight_layout(); save_small(fig, os.path.join(here, "figures/sr3_ways_out.png"), dpi=130); plt.close(fig)

# sr4: picking the order pair by pair can loop
fig, a = plt.subplots(figsize=(7.2, 4.2))
pt = {"A1": (0, 0), "A2": (0, 2), "B2": (3, 0), "B1": (3, 2)}
def arrow(p, q, c, ls="-"):
    (x, y), (u, v) = pt[p], pt[q]
    a.annotate("", xy=(x + 0.88 * (u - x), y + 0.88 * (v - y)), xytext=(x + 0.12 * (u - x), y + 0.12 * (v - y)),
               arrowprops=dict(arrowstyle="->", color=c, lw=2, ls=ls))
arrow("A1", "A2", GREY); arrow("B2", "B1", GREY); arrow("B1", "A1", AQUA, "--"); arrow("A2", "B2", AQUA, "--")
for k, (x, y) in pt.items():
    a.plot([x], [y], "o", ms=26, color=BLUE if k[0] == "A" else ORANGE); a.text(x, y, k, ha="center", va="center", color="white", fontsize=11, weight="bold")
a.text(-0.35, 1, "before,\nat this place", ha="right", va="center", color=GREY, fontsize=10); a.text(3.35, 1, "before,\nat this place", ha="left", va="center", color=GREY, fontsize=10)
a.text(1.5, 2.25, "pair 1 says B1 first, pair 2 says A2 first", ha="center", fontsize=10.5)
a.text(1.5, -0.45, "A1, A2, B2, B1, A1: a loop. So one hidden order must cover every pair.", ha="center", fontsize=10.5)
a.set_xlim(-1.4, 4.4); a.set_ylim(-0.7, 2.5); a.axis("off")
fig.tight_layout(); save_small(fig, os.path.join(here, "figures/sr4_one_order_for_all.png"), dpi=130)
