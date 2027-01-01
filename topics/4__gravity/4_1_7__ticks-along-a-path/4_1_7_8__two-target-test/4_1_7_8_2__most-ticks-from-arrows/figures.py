"""Picture for 4.1.7.8.2 (most ticks, from arrows). Run by hand: python3 figures.py (needs matplotlib)."""
import pathlib, sys, math, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
HERE = pathlib.Path(__file__).parent / "figures"; HERE.mkdir(exist_ok=True)
from figure_save import save_small
ink, up, down, good = "#222222", "#2a6fbb", "#c8641e", "#2e8b57"
fig = plt.figure(figsize=(6.2, 7.6)); a = fig.add_axes((.02, .4, .96, .54)); b = fig.add_axes((.31, .06, .66, .29))
def dial(x, y, angle, color):
    a.add_patch(plt.Circle((x, y), .36, fill=False, ec="#bbbbbb", lw=1.2))
    dx, dy = .3 * math.sin(angle), .3 * math.cos(angle)
    a.annotate("", (x + dx, y + dy), (x - dx, y - dy), arrowprops=dict(arrowstyle="-|>", color=color, lw=2.4, shrinkA=0, shrinkB=0))
a.plot([0, 4.4], [4, 4], color=up, lw=5); a.plot([4.4, 5.6], [4, 1], color="#888888", lw=5); a.plot([5.6, 10.4], [1, 1], color=down, lw=5)
for i in range(4): dial(.55 + i, 4.62, .6, up)
for i in range(5): dial(6.15 + .95 * i, 1.62, .6 - i * 1.05, down)
for x, y in ((4.4, 4), (5.6, 1)): a.plot([x, x], [y, y + 1.1], color=ink, lw=3.5)
a.text(0, 5.85, "On the ledge it rests:\nall its arrows turn together.", color=up, fontsize=13, va="center")
a.text(4.65, 4.75, "a post", color=ink, fontsize=12); a.text(3.95, 1.15, "a post", color=ink, fontsize=12)
a.text(5.95, 3.05, "On the ground it runs:\nits arrows are staggered,\nand sweep past the post.", color=down, fontsize=13, va="center")
a.annotate("", (9.9, .5), (7.2, .5), arrowprops=dict(arrowstyle="-|>", color=ink, lw=2)); a.text(0, 2.6, "The ramp can't add\nor lose a turn.", color="#555555", fontsize=13, va="center")
a.set_xlim(-.2, 10.6); a.set_ylim(.2, 6.4); a.set_aspect("equal"); a.axis("off"); a.set_title("Why would it speed up?", fontsize=17, color=ink, pad=8)
for y, (name, n, color) in enumerate([("ground, running", 5, good), ("ground, at rest", 4, "#b5b5b5"), ("ledge, at rest", 5, up)]):
    b.barh(y, n, color=color, height=.6); b.text(n + .12, y, {5: "5", 4: "4, too few"}[n], va="center", fontsize=14, color=ink)
b.set_yticks(range(3), ["ground, running", "ground, at rest", "ledge, at rest"], fontsize=13); b.set_xlim(0, 6.6); b.set_xticks([])
for side in ("top", "right", "bottom"): b.spines[side].set_visible(False)
b.tick_params(length=0); b.set_title("Turns that the post sees each second", fontsize=14, color=ink, loc="left")
fig.text(.5, .012, "Drawn far too big: five turns to four, and a run at six tenths of light speed.", ha="center", fontsize=10.5, color="#555555")
save_small(fig, HERE / "ma1_two_posts.png", dpi=150)
