"""3.3.3.4.35 figure. le1: a log of events with each one's line through it, and two clocks that meet three times and disagree in between. le2: the action behind two readings, with a shared event counted once."""
import os, sys, pathlib, runpy
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small, overlapping_words
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, PALE, BLUE, ORANGE, GREEN = "#191919", "#666666", "#d8d8d8", "#1f6fc4", "#d9620f", "#3b8a4a"
plt.rcParams.update({"font.size": 15, "text.color": INK})
checks = runpy.run_path(os.path.join(here, "checks.py"), run_name="figures"); A, B = checks["A"], checks["B"]
fig, (log, two) = plt.subplots(1, 2, figsize=(12, 8)); fig.subplots_adjust(left=.01, right=.99, top=.98, bottom=.01, wspace=.03)
for ax in (log, two): ax.axis("off"); ax.set_xlim(0, 10); ax.set_ylim(0, 13.4)

# the log: each event and who took part in it
EVENTS = [((1.6, 1.6), "a"), ((4.8, 1.9), "b"), ((8.0, 1.7), "c"), ((3.2, 4.1), "ab"), ((6.7, 5.0), "bc"), ((1.7, 6.6), "a"), ((8.2, 7.4), "c"), ((4.4, 8.6), "abc")]
SHADE = {"a": BLUE, "b": ORANGE, "c": GREEN}; START = {"a": (1.6, .7), "b": (4.8, .7), "c": (8.0, .7)}; END = {"a": (2.9, 10.3), "b": (4.6, 10.3), "c": (6.4, 10.3)}
for who, shade in SHADE.items():
    through = [START[who]] + [p for p, parties in EVENTS if who in parties] + [END[who]]
    log.plot(*zip(*through), color=shade, lw=4, solid_joinstyle="round", zorder=1)
for (x, y), parties in EVENTS: log.scatter([x], [y], s=520 if len(parties) > 1 else 210, color=INK, zorder=2)
for (x, y), parties, words, side in ((*EVENTS[3], "two take part", -1), (*EVENTS[7], "three take part", -1)):
    log.text(x + .55 * side, y - .05, words, ha="left" if side > 0 else "right", va="center", fontsize=14, color=GREY)
log.text(.3, 12.7, "The log is made of events", fontsize=19)
log.text(.3, 11.3, "Each dot is an event. Each line is a view:\nthe events that one of them went through.", fontsize=15, color=GREY, linespacing=1.3)

# two clocks, three meetings
half = [(0, 0), (5, 3), (10, 0), (20, 0)]; back = [(0, 0), (10, 0), (15, -3), (20, 0)]
put = lambda t, x: (5.2 + .78 * x, .9 + .47 * t)
for road, shade in ((back, BLUE), (half, ORANGE)):
    two.plot(*zip(*[put(t, x) for t, x in road]), color=shade, lw=4, solid_joinstyle="round", zorder=1)
    for (t0, x0), (t1, x1) in zip(road, road[1:]):
        ticks = round(((t1 - t0) ** 2 - (x1 - x0) ** 2) ** .5)
        two.scatter(*zip(*[put(t0 + (t1 - t0) * k / ticks, x0 + (x1 - x0) * k / ticks) for k in range(1, ticks)]), s=34, color="white", edgecolor=shade, linewidth=1.6, zorder=2)
for t, m in ((0, "first"), (10, "second"), (20, "third")):
    x, y = put(t, 0); two.scatter([x], [y], s=520, color=INK, zorder=3)
    dy = {0: 0, 10: 0, 20: 0}[t]
    two.text(x - .55, y + dy, A[m], ha="right", va="center", fontsize=19, color=BLUE, weight="bold"); two.text(x + .55, y + dy, B[m], ha="left", va="center", fontsize=19, color=ORANGE, weight="bold")
two.text(8.0, put(10, 0)[1], "two ticks\napart", color=GREY, fontsize=14, va="center"); two.text(8.0, put(20, 0)[1], "agree again", color=GREY, fontsize=14, va="center")
two.text(.3, 12.7, "Two clocks that meet can share a step", fontsize=19)
two.text(.3, 11.3, "Read since they last met, the ticks they differ by\nbelong to both clocks and to neither alone.", fontsize=15, color=GREY, linespacing=1.3)
assert not (bad := overlapping_words(fig)), bad
save_small(fig, os.path.join(here, "figures", "le1_log_of_events.png"), dpi=100)

# le2: what lies behind a reading here and a reading there, with an action for each event; the shared one counts once
from matplotlib.patches import Circle
fig, ax = plt.subplots(figsize=(9, 5.6)); fig.subplots_adjust(left=.01, right=.99, top=.98, bottom=.01); ax.axis("off"); ax.set_xlim(0, 9); ax.set_ylim(0, 5.6); ax.set_aspect("equal")
own, shared, far = (2, 1, 4), (3,), (5, 1)
for x, shade in ((3.55, BLUE), (5.45, ORANGE)): ax.add_patch(Circle((x, 2.1), 1.65, facecolor=shade, alpha=.13, lw=0)); ax.add_patch(Circle((x, 2.1), 1.65, fill=False, edgecolor=shade, lw=3))
for spots, amounts, shade in ((((2.6, 2.9), (2.9, 1.9), (3.1, 1.05)), own, BLUE), (((4.5, 2.1),), shared, INK), (((6.1, 2.8), (6.0, 1.4)), far, ORANGE)):
    for (x, y), a in zip(spots, amounts): ax.scatter([x], [y], s=760, color=shade, zorder=2); ax.text(x, y - .02, a, color="white", fontsize=17, weight="bold", ha="center", va="center", zorder=3)
ax.text(1.7, 2.1, "behind here", color=BLUE, ha="right", va="center"); ax.text(7.3, 2.1, "behind there", color=ORANGE, ha="left", va="center")
ax.text(.2, 5.1, "An event behind both counts once", fontsize=19)
ax.text(.2, 4.45, f"Each number is an event's action. Here {sum(own + shared)}, there {sum(shared + far)}, together {sum(own + shared + far)}.\n{sum(own + shared)} and {sum(shared + far)} count the {shared[0]} twice, so it comes off once. That part belongs to both.", color=GREY, linespacing=1.3, va="center")
assert not (bad := overlapping_words(fig)), bad
save_small(fig, os.path.join(here, "figures", "le2_counted_once.png"), dpi=100)
