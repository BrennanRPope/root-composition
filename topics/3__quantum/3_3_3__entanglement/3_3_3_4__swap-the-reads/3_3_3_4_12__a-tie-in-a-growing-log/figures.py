"""3.3.3.4.12 figure: four finished logs of one growth rule with a tie, for the two orders and the two sides of the coin."""
import os, random, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from growing import Rule, grow
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, LINE, BLUE, ORANGE = "#191919", "#666666", "#c4c4c4", "#1f6fc4", "#d9620f"; SOFT = {0: "#e6effa", 1: "#fdece1"}
plt.rcParams.update({"font.size": 11, "text.color": INK})
A, B = 3, 4; PARENTS = {0: (), 1: (), 2: (), A: (0, 1), B: (1, 2), 5: (A,), 6: (A,), 7: (B,), 8: (5, 6)}; AT = {0: (0, 0), 1: (2, 0), 2: (4, 0), A: (1, 1.1), B: (3, 1.1), 5: (.4, 2.2), 6: (1.6, 2.2), 7: (3.4, 2.2), 8: (1, 3.2)}
RULE = Rule(PARENTS, [(A, B, lambda x, y: False)], lambda e, r: 0 if e not in (5, 6, 7) or r[0][1] else None, lambda e, r: 0)
fig, a = plt.subplots(figsize=(13, 7)); X0, Y0 = {0: 0, 1: 9.2}, {0: 5.2, 1: 0}; logs = {(d, c): grow(RULE, (d,), (c,), random.Random(1))[0] for d in (0, 1) for c in (0, 1)}
assert logs[0, 0] == logs[1, 1] != logs[0, 1] == logs[1, 0]
for (d, c), h in logs.items():
    x0, y0 = X0[c], Y0[d]; kind = h[A][1]; at = lambda e: (x0 + AT[e][0], y0 + AT[e][1])
    a.add_patch(plt.matplotlib.patches.FancyBboxPatch((x0 - .5, y0 - .45), 5, 4.1, boxstyle="round,pad=.12", fc=SOFT[kind], ec="none"))
    for e in h:
        for p in PARENTS[e]: a.plot(*zip(at(p), at(e)), color=GREY, lw=1.5, zorder=1)
    a.plot(*zip(at(A), at(B)), color=INK, lw=1.8, ls=(0, (3, 3)), zorder=1)
    for e in h:
        end = e in (A, B); a.plot(*at(e), "o", ms=21 if end else 11, color=(BLUE if kind == 0 else ORANGE) if end else INK, zorder=3)
        if end: a.text(*at(e), "yes" if h[e][1] else "no", color="white", ha="center", va="center", fontsize=9.5, zorder=4)
    f = B if d else A; a.text(at(f)[0] + (.42 if d else -.42), at(f)[1] - .02, "1st", ha="left" if d else "right", va="center", color=GREY, fontsize=10)
for c in (0, 1): a.annotate("", (X0[1 - c] + (-.75 if c == 0 else 4.75), Y0[1] + 2.4), (X0[c] + (4.75 if c == 0 else -.75), Y0[0] + 1.0), arrowprops=dict(arrowstyle="<|-|>", color=BLUE if logs[0, c][A][1] == 0 else ORANGE, lw=2.4))
a.text(6.95, 5.55, "the same log", ha="center", va="bottom", color=GREY)
a.text(2, 9.35, "coin says no", ha="center", fontsize=12.5); a.text(11.2, 9.35, "coin says yes", ha="center", fontsize=12.5)
for d, w in ((0, "left end\nborn first"), (1, "right end\nborn first")): a.text(-1.0, Y0[d] + 1.6, w, ha="right", va="center", fontsize=12.5)
a.set_xlim(-3.1, 14.2); a.set_ylim(-.7, 9.9); a.set_aspect("equal"); a.axis("off"); fig.tight_layout(); save_small(fig, os.path.join(here, "figures/gl1_two_piles.png"), dpi=125)
