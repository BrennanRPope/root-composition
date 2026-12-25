"""Pictures for page 4.4.39, drawn with Pillow alone, from results.json and a small run."""
import json
import pathlib
import sys
from math import cos, pi, sin

from loop import Loop

sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from draw_small import BLUE, GREY, INK, ORANGE, PALE, RED, Canvas, Panel
from figure_save import save_small

data = json.loads(pathlib.Path(__file__).with_name("results.json").read_text())

# ---- ob1: a loop grown from one event
c = Canvas(1060, 640)
c.text(30, 18, "Space as a loop, grown from one event", 21, bold=True)
c.text(30, 50, "Each ring is a later moment. Every dot is an event, joined by its two strands to the ring before. Orange: an account had room for two, and split.", 14, GREY)
for (share, halves), lab, cx in zip((((1, 2), True), ((2, 3), True)), ("Everything shared in halves: all split at once", "Room shared two to one: splits spread evenly"), (270, 790)):
    h, step = Loop(24, 0.9, share, halves=halves), 10.4

    def spot(t, i):
        a = 2 * pi * (i / h.n[t] + h.drift[t]) - pi / 2
        return cx + step * t * cos(a), 350 + step * t * sin(a)
    for t in range(1, 25):
        for k in range(h.n[t - 1]):
            first, last = int(h.at[t][k]), int(h.at[t][k + 1]) - 1
            c.line([spot(t - 1, k), spot(t, first)], (206, 212, 221), 1.1)
            c.line([spot(t - 1, k + 1), spot(t, last)], (206, 212, 221), 1.1)
    for t in range(1, 25):
        for k in range(h.n[t - 1]):
            first, last = int(h.at[t][k]), int(h.at[t][k + 1])
            for i in range(first, last):
                c.dot(*spot(t, i), 3.4 if last - first == 2 else 2.7, ORANGE if last - first == 2 else BLUE)
    c.dot(cx, 350, 7, INK)
    c.text(cx, 616, lab, 15, INK, "ma", bold=True)
save_small(c, "figures/ob1_two_loops.png")

# ---- ob2: how even space grows
c = Canvas(1060, 470)
c.text(30, 18, "Only one kind of share lets space grow evenly from one event", 21, bold=True)
p = Panel(c, (70, 100, 500, 400), (0, 400), (0, 450))
p.ticks([(v, str(v)) for v in (0, 100, 200, 300, 400)], [(v, str(v)) for v in (0, 200, 400)], "rows since the beginning", "events round the loop")
for key, col in (("halves", GREY), ("alike", ORANGE), ("even", BLUE)):
    p.line(range(len(data[key])), data[key], col, 2.2)
for y, s, col in ((122, "room two to one, gain in halves", BLUE), (144, "room and gain both two to one", ORANGE), (166, "everything in halves", GREY)):
    c.line([(88, y), (112, y)], col, 3)
    c.text(120, y, s, 14, INK, "lm")
q = Panel(c, (600, 100, 1030, 400), (0.48, 0.96), (0, 30))
q.ticks([(1 / 2, "1:1"), (2 / 3, "2:1"), (4 / 5, "4:1"), (8 / 9, "8:1")], [(v, f"{v}%") for v in (0, 10, 20, 30)], "how the room is shared, larger to smaller", "swing in events per unit of room")
pts = sorted(data["swing"])
q.line([a for a, v in pts if v < 30], [v for a, v in pts if v < 30], (190, 198, 210), 1.6)
for a, v in pts:
    good = any(abs(a / (1 - a) - 2 ** k) < 1e-6 for k in (1, 2, 3, 4))
    if v < 30:
        c.dot(*q.at(a, v), 5, BLUE if good else GREY)
c.text(q.at(0.66, 27)[0], q.at(0.5, 27)[1], "1:1 is off the top, at 68%", 13, GREY, "lm")
save_small(c, "figures/ob2_even_growth.png")

# ---- ob3: content on one stretch
x, got, want = data["stretch"]
c = Canvas(900, 430)
c.text(30, 18, "Content on one stretch of the loop bends space there, and not beside it", 20, bold=True)
p = Panel(c, (80, 90, 870, 360), (-0.02, 0.98), (-0.55, 0.12))
c.poly([p.at(0.3, -0.55), p.at(0.7, -0.55), p.at(0.7, 0.12), p.at(0.3, 0.12)], fill=(247, 236, 226))
p.ticks([(0, "0"), (0.25, "a quarter"), (0.5, "half"), (0.75, "three quarters")], [(v, str(v)) for v in (0, -0.2, -0.4)], "place round the loop (shaded: where the content is)", "bend of a patch")
p.line(x, want, INK, 1.8)
p.dots(x, got, 5, RED)
c.text(100, 306, "red: measured by counting\nline: the rule of 4.4.35", 14, INK)
save_small(c, "figures/ob3_one_stretch.png")
