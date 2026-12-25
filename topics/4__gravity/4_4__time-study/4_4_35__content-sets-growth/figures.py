"""Pictures for page 4.4.35, drawn with Pillow alone. Run checks.py first (it writes results.json)."""
import json
import pathlib
import sys
import numpy as np
from growth import Growth

sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from draw_small import BLUE, GREEN, GREY, INK, ORANGE, PALE, RED, VIOLET, Canvas, Panel
from figure_save import save_small

# ---- cg1: two histories, seen as the paths of marks at rest
PLACES, ROWS, PULL = 60, 1200, 7.5e-5
clump = [1.0 * (26 <= i < 34) for i in range(PLACES)]
c = Canvas(1080, 640)
c.text(30, 18, "Content slows the growth of the space it sits in, so things fall together across it", 21, bold=True)
c.text(30, 50, "Each line is a mark at rest. Up: rows of the history. Across: events between a mark and the middle.", 14, GREY)
for col, (content, lab) in enumerate(((None, "Nothing there: the marks drift apart evenly. Flat"), (clump, "A clump in the middle: marks on either side bend together"))):
    x0 = 30 + 525 * col
    c.text(x0, 82, lab, 15, INK, bold=True)
    p = Panel(c, (x0, 108, x0 + 500, 580), (-1900, 1900), (0, ROWS))
    h = Growth(PLACES, 40, [0.1] * PLACES, content or [0] * PLACES, PULL if content else 0, ROWS)
    ts = range(0, ROWS + 1, 40)
    mid = [int(np.searchsorted(h.rows[t], PLACES / 2)) for t in ts]
    path = {k: [int(np.searchsorted(h.rows[t], k)) - m for t, m in zip(ts, mid)] for k in range(10, 51, 2)}
    if content:
        pts = [p.at(a, t) for a, t in zip(path[26], ts)] + [p.at(a, t) for a, t in zip(path[34], ts)][::-1]
        c.poly(pts, fill=(247, 221, 214))
    for k, q in path.items():
        on = content and 26 <= k <= 34
        pts = [(a, t) for a, t in zip(q, ts) if abs(a) < 1900]
        c.line([p.at(*z) for z in pts], RED if on else BLUE, 2.4 if k in (22, 38) else 1.4)
c.text(30, 596, "Shaded: where the clump sits. It takes a little off the number of new strands that start there, every row, for good.", 14, INK)
save_small(c, "figures/cg1_fall_together.png")

# ---- cg2: bend against content turns
r = json.load(open("results.json"))
c = Canvas(1000, 560)
c.text(30, 18, "How much a patch bends, against the content turns inside it", 21, bold=True)
c.text(30, 50, "Every dot is one patch between light rays, read from order and counts alone. The line is the rule; nothing is fitted.", 14, GREY)
p = Panel(c, (90, 90, 690, 490), (-0.55, 0.05), (-0.58, 0.08))
for k in range(-5, 1):
    c.line([p.at(k / 10, -0.58), p.at(k / 10, 0.08)], PALE, 1)
    c.line([p.at(-0.55, k / 10), p.at(0.05, k / 10)], PALE, 1)
    c.text(p.at(k / 10, 0)[0], 498, f"{k / 10:.1f}", 13, GREY, "ma")
    c.text(80, p.at(0, k / 10)[1], f"{k / 10:.1f}", 13, GREY, "rm")
c.line([p.at(-0.55, -0.55), p.at(0.05, 0.05)], INK, 1.5)
for i, (key, col, lab) in enumerate((("even", BLUE, "content everywhere"), ("clump", RED, "on a clump"), ("moving", ORANGE, "content on the move,\nup to 3/5 of light speed"),
                                     ("beside", VIOLET, "beside a clump: flat\n(drawn a little to the right)"), ("none", GREEN, "nothing there: flat"))):
    for e, m in r[key]:
        c.dot(*p.at(e + (0.012 if key == "beside" else 0), m), 4, col)
    y = 120 + 58 * i
    c.dot(720, y + 9, 6, col)
    c.text(736, y, lab, 15, col)
c.text(390, 522, "minus two times the pull times the content turns inside", 14, INK, "ma")
c.text(90, 70, "bend, from four corner counts", 14, INK)
save_small(c, "figures/cg2_bend.png")

# ---- cg3: the local rule
c = Canvas(1000, 320)
c.text(30, 18, "How space grows: an event splits in two", 21, bold=True)
c.text(30, 50, "Strands run up, half to the left and half to the right. Red strands are new.", 14, GREY)


def net(x0, title, split):
    c.text(x0, 84, title, 15, INK, bold=True)
    up, wide = 62, 58
    row0 = [x0 + 40 + wide * i for i in range(6)]
    y0 = 280
    row1 = [((a + b) / 2, None) for a, b in zip(row0, row0[1:])]
    pos1 = []
    for i, (x, _) in enumerate(row1):
        if split and i == 2:
            pos1 += [(x - 16, "a"), (x + 16, "b")]
        else:
            pos1.append((x, ""))
    y1, y2 = y0 - up, y0 - 2 * up
    for i, a in enumerate(row0):
        if i < 5:
            x = [q for q in pos1 if q[1] != "b"][i][0]
            c.line([(a, y0), (x, y1)], BLUE, 2)
        if i > 0:
            x = [q for q in pos1 if q[1] != "a"][i - 1][0]
            c.line([(a, y0), (x, y1)], BLUE, 2)
    row2 = [(a[0] + b[0]) / 2 for a, b in zip(pos1, pos1[1:])]
    for i, x in enumerate(row2):
        c.line([(pos1[i][0], y1), (x, y2)], RED if pos1[i][1] == "b" else BLUE, 2)
        c.line([(pos1[i + 1][0], y1), (x, y2)], RED if pos1[i + 1][1] == "a" else BLUE, 2)
    for x in row0:
        c.dot(x, y0, 6, INK)
    for x, k in pos1:
        c.dot(x, y1, 6, RED if k else INK)
    for x in row2:
        c.dot(x, y2, 6, INK)
    c.text(x0, 108, f"rows of {len(row0)}, {len(pos1)}, {len(row2)} events" + ("" if not split else ": one more than without the split"), 14, GREY)


net(40, "No start", False)
net(520, "A start: one event becomes two neighbours", True)
save_small(c, "figures/cg3_split.png")
