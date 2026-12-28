"""The picture of 3.3.3.4.36: how much the push changes, and which pulls that lets through."""
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.append(os.path.join(HERE, *[os.pardir] * 5, "tools"))
from figure_save import overlapping_words, save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

INK, GREY, BLUE, ORANGE = "#191919", "#666666", "#1f6fc4", "#d9620f"
plt.rcParams.update({"font.size": 14, "text.color": INK})
gaps = list(range(6))
fig, axes = plt.subplots(2, 2, figsize=(11.5, 8.6), gridspec_kw={"height_ratios": [1, 1.05]})
fig.subplots_adjust(left=.03, right=.99, top=.9, bottom=.03, wspace=.08, hspace=.34)
for ax in axes.flat:
    ax.axis("off"); ax.set_xlim(-.5, 7.4)

for column, (stride, title) in enumerate(((1, "The push changes by one"), (2, "The push changes by two"))):
    top, low = axes[0, column], axes[1, column]
    top.set_title(title, loc="left", fontsize=18, pad=24); top.set_ylim(-1.3, 12.3)
    for g in gaps:
        top.plot([g - .02, g + 1.02], [stride * g] * 2, color=INK, lw=4)
        if g: top.plot([g, g], [stride * (g - 1), stride * g], color=BLUE, lw=4)
    top.text(3.15, stride * 2.5 - (.8 if stride == 1 else .1), f"shared step: {stride}", color=BLUE, va="top" if stride == 1 else "center")
    top.text(-.3, 11.7, "the push, as the gap grows", color=GREY)
    pull = [g * .9 + (.0 if stride == 1 else (g % 2) * 2.1) for g in range(7)]
    low.set_ylim(-2.4, 9.6)
    low.text(-.3, 8.7, "a pull that hides the order", color=GREY)
    low.plot(range(7), pull, color=GREY, lw=1.6, zorder=1)
    low.scatter(range(7), pull, s=150, color=[INK if stride == 1 or g % 2 == 0 else ORANGE for g in range(7)], zorder=3)
    for g in range(0, 7 - stride, stride if stride == 1 else 1):
        a, b = (g, pull[g]), (g + stride, pull[g + stride])
        low.annotate("", b, a, arrowprops=dict(arrowstyle="-|>", color=BLUE, lw=2.4, shrinkA=9, shrinkB=9, mutation_scale=17, connectionstyle=f"arc3,rad={-.35 if stride == 1 or g % 2 else .35}"))
    low.text(-.3, -1.9, f"every stride of {'one' if stride == 1 else 'two'} adds the same: {'only straight passes' if stride == 1 else 'a zigzag passes too'}", color=INK)
if words := overlapping_words(fig):
    raise SystemExit(f"words on top of each other: {words}")
save_small(fig, os.path.join(HERE, "figures", "sa1_shared_step.png"), dpi=100)
