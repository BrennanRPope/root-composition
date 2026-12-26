"""3.3.3.4.30 figures. wr1: a hand passed on with a quarter turn makes the other hand longer or shorter by the gap. wr2: one newcomer, one more turn for each one who is there. wr3: the clocks follow the clock net, the closer the faster a full cell turns. wr4: the average hand of many strands."""
import os, sys, pathlib, runpy
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small, overlapping_words
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, PALE, BLUE, ORANGE = "#191919", "#666666", "#d8d8d8", "#1f6fc4", "#d9620f"
plt.rcParams.update({"font.size": 16, "text.color": INK})
checks = runpy.run_path(os.path.join(here, "checks.py"), run_name="figures")


def save(fig, name):
    assert not (bad := overlapping_words(fig)), bad
    save_small(fig, os.path.join(here, "figures", name), dpi=105)


def arrow(ax, a, b, color, lw=3.5): ax.annotate("", (b.real, b.imag), (a.real, a.imag), arrowprops=dict(arrowstyle="-|>", color=color, lw=lw, shrinkA=0, shrinkB=0, mutation_scale=18))


# wr1: own hand up. The neighbour's hand, a quarter turn further, is added in small
fig, axes = plt.subplots(1, 3, figsize=(10, 5.6)); fig.subplots_adjust(left=.01, right=.99, top=.72, bottom=.16, wspace=.02)
own, go = np.exp(1j * np.pi / 2), .42
for ax, lean, name, result in zip(axes, (0, -50, 50), ("No gap", "The neighbour leans right", "The neighbour leans left"), ("as much as before", "more stands here", "less stands here")):
    other = own * np.exp(1j * np.radians(lean)); passed = go * 1j * other; new = np.sqrt(1 - go ** 2) * own + passed
    ax.set_aspect("equal"); ax.axis("off"); t = np.linspace(0, 2 * np.pi, 200); ax.plot(np.cos(t), np.sin(t), color=PALE, lw=2)
    arrow(ax, 0j, other, GREY, 2.2); arrow(ax, 0j, np.sqrt(1 - go ** 2) * own, INK, 3); arrow(ax, np.sqrt(1 - go ** 2) * own, new, ORANGE, 3.5); arrow(ax, 0j, new, BLUE, 4)
    ax.set_xlim(-1.35, 1.35); ax.set_ylim(-1.1, 1.45); ax.set_title(name, fontsize=17); ax.text(0, -1.3, result, ha="center", color=BLUE, clip_on=False)
fig.text(.03, .925, "A quarter turn on the way over makes the gap move the amount", fontsize=20)
fig.text(.03, .835, "Black: what stays of a cell's hand. Grey: the neighbour's hand. Orange: what comes over from it,\nturned a quarter turn to the left. Blue: the new hand. Its square is what stands in the cell.", color=GREY, fontsize=14, va="center", linespacing=1.3)
save(fig, "wr1_what_moves.png")

# wr2: handshakes
fig, axes = plt.subplots(2, 4, figsize=(10, 6.2), gridspec_kw=dict(height_ratios=(1.15, 1))); fig.subplots_adjust(left=.02, right=.98, top=.76, bottom=.1, hspace=.12, wspace=.1)
for there, (top, low) in enumerate(axes.T):
    for ax in (top, low): ax.set_aspect("equal"); ax.axis("off")
    spots = [np.exp(1j * (np.pi / 2 + 2 * np.pi * k / max(there, 1))) * (.62 if there > 1 else 0) for k in range(there)]; comes = 1.75 + 0j
    for z in spots: top.plot((z.real, comes.real), (z.imag, comes.imag), color=ORANGE, lw=2.6, zorder=1); top.plot(z.real, z.imag, "o", color=INK, ms=13, zorder=2)
    top.add_patch(plt.Circle((0, 0), 1.05, fill=False, color=PALE, lw=2)); top.plot(comes.real, 0, "o", color=BLUE, ms=13, zorder=2); top.set_xlim(-1.2, 2.1); top.set_ylim(-1.2, 1.2)
    t = np.linspace(0, 2 * np.pi, 200); low.plot(np.cos(t), np.sin(t), color=PALE, lw=2); rate = np.radians(35)
    arrow(low, 0j, 1j, GREY, 2.5); arrow(low, 0j, 1j * np.exp(-1j * rate * there), BLUE, 4)
    if there: s = np.linspace(0, there * rate, 60); low.plot(.5 * np.sin(s), .5 * np.cos(s), color=ORANGE, lw=2.6)
    low.set_xlim(-1.6, 1.6); low.set_ylim(-1.1, 1.1); low.text(0, -1.45, ("stands still", "1 small turn a tick", "2 a tick", "3 a tick")[there], ha="center", clip_on=False)
fig.text(.03, .93, "How many stand here is how fast the clock turns", fontsize=20)
fig.text(.03, .845, "One more comes in (blue) and meets each one who is there. Each meeting adds one small fixed turn\n(orange), so the hand goes on by as many turns a tick as there are meetings.", color=GREY, fontsize=14, va="center", linespacing=1.3)
save(fig, "wr2_who_is_there.png")

# wr3: one cell of the ring against its clock in the net
fig, axes = plt.subplots(3, 1, figsize=(8, 9.2), sharex=True); fig.subplots_adjust(left=.03, right=.95, top=.83, bottom=.07, hspace=.3)
net = checks["level"](checks["net_run"](checks["start"], .1, 300))[:, 3]
for ax, rate, words in zip(axes, (1, 10, 100), ("a full cell turns its hand by 1 radian a tick", "by 10 radians a tick", "by 100 radians a tick")):
    ax.plot(net, color=PALE, lw=7, solid_capstyle="round"); ax.plot(checks["level"](checks["ring_run"](checks["start"], .1, rate, 300)[0])[:, 3], color=BLUE, lw=2)
    ax.set_title(words, loc="left", fontsize=15, color=GREY); ax.set_yticks([]); ax.tick_params(length=0, labelcolor=GREY); ax.set_xlim(0, 300)
    for side in ("top", "right", "left"): ax.spines[side].set_visible(False)
axes[-1].set_xlabel("ticks", color=GREY); fig.text(.03, .955, "The clock net comes out, and nothing is fitted", fontsize=20)
fig.text(.03, .9, "One of twelve clocks on a ring, and how it swings. Grey: the clock net.\nBlue: a hand whose own amount sets its rate.", color=GREY, fontsize=14, va="center", linespacing=1.3)
save(fig, "wr3_the_clock_net_comes_out.png")

# wr4: many strands
fig, ax = plt.subplots(figsize=(8, 6.6)); fig.subplots_adjust(left=.05, right=.76, top=.8, bottom=.12); ax.plot(checks["pendulum"](.02, 60, 1.), color=PALE, lw=9, solid_capstyle="round")
for strands, color, lw in ((20, ORANGE, 2.4), (80, GREY, 2), (800, BLUE, 2.6)):
    line = np.unwrap(checks["many_run"](strands, .02, 1, 60, 1.)[0][:, 0]); ax.plot(line, color=color, lw=lw); ax.text(61.5, line[-1], f"{strands} strands", color=color, va="center")
for side in ("top", "right", "left"): ax.spines[side].set_visible(False)
ax.axhline(0, color=PALE, lw=1); ax.set_yticks([]); ax.tick_params(length=0, labelcolor=GREY); ax.set_xlabel("ticks", color=GREY); ax.set_xlim(0, 60)
fig.text(.03, .935, "Many strands keep a direction for longer", fontsize=20); fig.text(.03, .865, "The gap between two cells. Grey band: the clock net. Lines: the average hand\nof 20, 80 and 800 strands.", color=GREY, fontsize=14, va="center", linespacing=1.3)
save(fig, "wr4_many_strands.png")
