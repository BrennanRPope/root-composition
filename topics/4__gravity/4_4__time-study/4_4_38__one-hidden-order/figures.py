"""Pictures for page 4.4.38, drawn with Pillow alone."""
import pathlib
import random
import sys

sys.path.append(str(pathlib.Path(__file__).resolve().parents[1] / "4_4_37__where-events-are-written"))
from accounts import Accounts
from births import Log

sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from draw_small import BLUE, GREY, INK, ORANGE, PALE, RED, Canvas, Panel
from figure_save import save_small


def first_row(places, per, content, pull):
    h = Accounts(places, per, [0.1] * places, content, pull, 0)
    return [tuple(int(v) for v in t) for t in zip(*h.first)]


def placed(log):
    """Where to draw each birth: across by its turn within its depth, up by depth."""
    rows = {}
    for b in log.births:
        rows.setdefault(b.chain, []).append(b)
    spot = {}
    for t, bs in rows.items():
        # left to right: a birth lies right of another when its parents do
        key = {}
        for b in bs:
            key[id(b)] = where[id(b.left.birth)] + where[id(b.right.birth)] if b.left else None
        if t == 0:
            order = bs
        else:
            order = sorted(bs, key=lambda b: (at[id(b.left)], at[id(b.right)]))
        n = sum(len(b.events) for b in order)
        i = 0
        where, at = dict(where) if t else {}, dict(at) if t else {}
        for b in order:
            for e in b.events:
                at[id(e)] = i - (n - 1) / 2
                i += 1
            where[id(b)] = at[id(b.events[0])]
            spot[id(b)] = (sum(at[id(e)] for e in b.events) / len(b.events), t)
    return spot


# ---- oh1: one history, three ways to grow it
start = first_row(8, 5, [0, 0, 0, 1, 1, 0, 0, 0], 0.003)
c = Canvas(1100, 470)
c.text(30, 18, "Three birth orders, half way through. All three end in the same history", 21, bold=True)
c.text(30, 50, "Up is later. Blue: born so far, darker for later births. Grey: still to come.", 14, GREY)
for k, (order, lab) in enumerate((("least behind", "Least behind it first"), ("deepest first", "One corner as far as it will go"), (random.Random(4), "Any ready event, at random"))):
    log = Log(start, 26, order)
    spot = placed(log)
    p = Panel(c, (30 + 355 * k, 112, 360 + 355 * k, 440), (-21, 21), (-1, 27))
    c.text(30 + 355 * k, 84, lab, 15, INK, bold=True)
    half = len(log.births) // 2
    for i, b in enumerate(log.births):
        x, y = p.at(*spot[id(b)])
        if i < half:
            f = i / half
            c.dot(x, y, 3.4, tuple(int(u + (v - u) * f) for u, v in zip((170, 200, 235), (20, 60, 140))))
        else:
            c.dot(x, y, 2.4, (214, 217, 222))
save_small(c, "figures/oh1_three_orders.png")

# ---- oh2: the two clocks on a clump
P = 20
content = [2.2 * (8 <= i < 12) for i in range(P)]
log = Log(first_row(P, 10, content, 0.0008 / 2.2 * 1.0), 120)
spot = placed(log)
c = Canvas(1000, 520)
c.text(30, 18, "Two clocks from the same log part where the content is", 21, bold=True)
c.text(30, 50, "Up is later. Grey lines: events with equally long chains behind them. Red lines: events with equally many events behind them.", 14, GREY)
p = Panel(c, (60, 90, 940, 470), (-100, 100), (0, 112))
inner = [b for b in log.births if b.chain and abs(spot[id(b)][0]) < 95]
toll = {t: [spot[id(b)][0] for b in log.births if b.chain == t and b.events[0].toll] for t in range(0, 113, 4)}
left, right = [(min(v), t) for t, v in toll.items()], [(max(v), t) for t, v in toll.items()]
c.poly([p.at(*q) for q in left] + [p.at(*q) for q in right[::-1]], fill=(247, 226, 214))
for t in range(20, 101, 20):
    xs = [spot[id(b)][0] for b in log.births if b.chain == t]
    c.line([p.at(max(-100, min(xs)), t), p.at(min(100, max(xs)), t)], (170, 176, 186), 1.6)
mid = {t: min((b for b in log.births if b.chain == t), key=lambda b: abs(spot[id(b)][0])) for t in range(20, 101, 20)}
for t, m in mid.items():
    line = {}
    for b in inner:
        x = round(spot[id(b)][0] / 4) * 4
        gap = abs(b.count - m.count)
        if x not in line or gap < line[x][0]:
            line[x] = (gap, b)
    near = 0.02 * m.count + 3
    pts = []
    for x in sorted(line):
        # between the two depths whose counts lie either side of the wanted one
        col = sorted((b for b in inner if abs(spot[id(b)][0] - x) <= 2.5), key=lambda b: b.count)
        lo = [b for b in col if b.count <= m.count]
        hi = [b for b in col if b.count > m.count]
        if lo and hi:
            a, z = lo[-1], hi[0]
            f = (m.count - a.count) / (z.count - a.count)
            pts.append(p.at(x, a.chain + f * (z.chain - a.chain)))
    if len(pts) > 1:
        c.line(pts, RED, 2.4)
c.text(500, 480, "Shaded: where the content sits. Space grew less there, so a light cone reaches back over more events, and an equal count comes sooner.", 14, INK, "ma")
save_small(c, "figures/oh2_two_clocks.png")
