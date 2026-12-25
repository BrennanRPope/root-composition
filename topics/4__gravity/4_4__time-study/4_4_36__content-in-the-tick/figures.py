"""Pictures for page 4.4.36, drawn with Pillow alone."""
import pathlib
import sys

sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from draw_small import BLUE, GREEN, GREY, INK, ORANGE, PALE, RED, Canvas, Panel
from figure_save import save_small

# ---- ct1: one light cell, a patch of them, and the corners that are left
c = Canvas(1080, 520)
c.text(30, 18, "One small rule per cell adds up to one statement per patch", 21, bold=True)
c.text(30, 50, "Up is later. Light runs along the edges.", 14, GREY)
cx, cy, r = 190, 285, 95
c.text(30, 84, "One cell of light", 15, INK, bold=True)
c.poly([(cx, cy + r), (cx + r, cy), (cx, cy - r), (cx - r, cy)], fill=(247, 221, 214), outline=BLUE, w=2.5)
for (dx, dy), lab, an in (((0, r), "before", "ma"), ((r, 0), "right", "lm"), ((0, -r), "next", "mb"), ((-r, 0), "left", "rm")):
    c.dot(cx + dx, cy + dy, 7, INK)
    c.text(cx + dx * 1.13, cy + dy * (1.13 if dy else 1), lab, 15, INK, an)
c.text(cx, cy, "content\nturns here?", 14, RED, "mm")
c.text(cx, 430, "next = left + right − before\nless c for each content turn inside", 15, INK, "ma")
px, py, h = 660, 462, 28
c.text(400, 84, "A patch: every inner event is added twice and taken off twice", 15, INK, bold=True)
M, N = 6, 5
turns = {(1, 1), (2, 2), (3, 3), (4, 4), (2, 3)}


def at(i, j):
    return px + (i - j) * h, py - (i + j) * h


for i in range(M):
    for j in range(N):
        q = [at(i, j), at(i + 1, j), at(i + 1, j + 1), at(i, j + 1)]
        c.poly(q, fill=(247, 221, 214) if (i, j) in turns else None, outline=(190, 206, 228), w=1.2)
        if (i, j) in turns:
            c.dot(px + (i - j) * h, py - (i + j + 1) * h, 5, RED)
for i in range(M + 1):
    for j in range(N + 1):
        c.dot(*at(i, j), 2.5, (150, 170, 200))
for (i, j), lab, an, off in (((0, 0), "+ first", "ma", (0, 12)), ((M, 0), "− right", "lm", (14, 0)), ((M, N), "+ last", "mb", (0, -12)), ((0, N), "− left", "rm", (-14, 0))):
    x, y = at(i, j)
    c.dot(x, y, 8, BLUE)
    c.text(x + off[0], y + off[1], lab, 16, BLUE, an, bold=True)
c.text(800, 400, "Only the corners are left:\nfirst + last − left − right\n= −c × (turns inside)", 15, INK)
save_small(c, "figures/ct1_cell_and_patch.png")

# ---- ct2: two faces
c = Canvas(1080, 430)
c.text(30, 18, "Two known faces of gravity, one tick", 21, bold=True)
c.text(30, 50, "Size here means how much a place's own clock and ruler count for. Same rule, two situations.", 14, GREY)
c.text(30, 84, "A mark at rest: clocks run slowest there", 15, INK, bold=True)
p = Panel(c, (60, 112, 520, 360), (-10, 10), (0, 11))
c.line([p.at(-10, 10), p.at(0, 0.4), p.at(10, 10)], BLUE, 3)
for x in range(-10, 11, 2):
    c.dot(*p.at(x, 0.4 + abs(x) * 0.96), 4, BLUE)
c.dot(*p.at(0, 0.4), 8, RED)
c.text(p.at(0, 0)[0], 370, "place", 14, GREY, "ma")
c.text(66, 118, "size", 14, GREY)
c.text(290, 180, "the slope jumps by c\nwhere the content is", 14, INK, "ma")
c.text(560, 84, "Content everywhere alike: growth slows, tick by tick", 15, INK, bold=True)
p = Panel(c, (590, 112, 1050, 360), (0, 20), (0, 110))
c.line([p.at(t, 10 * t) for t in (0, 11)], (190, 190, 190), 2)
pts = [(t, 10 * t - t * (t - 1) / 2) for t in range(20)]
c.line([p.at(*q) for q in pts], BLUE, 2)
for q in pts:
    c.dot(*p.at(*q), 4, RED)
c.text(p.at(10, 0)[0], 370, "ticks", 14, GREY, "ma")
c.text(596, 118, "size", 14, GREY)
c.text(840, 118, "grey: with nothing there", 13, GREY)
c.text(840, 300, "each step up is\nc smaller than the last", 14, INK, "ma")
c.text(30, 396, "Where nothing is written, the four corners of every cell balance, and space is flat.", 14, INK)
save_small(c, "figures/ct2_two_faces.png")

# ---- ct3: which way content pushes
c = Canvas(1080, 420)
c.text(30, 18, "A floor for size and content together picks the sign", 21, bold=True)
c.text(30, 50, "The kept quantity's content part, against the size of the place where the content is. A push rolls downhill.", 14, GREY)
c.text(30, 84, "A push blind to the size: no floor either way", 15, INK, bold=True)
p = Panel(c, (60, 112, 520, 360), (-3, 3), (-4, 4))
c.line([p.at(-3, 0), p.at(3, 0)], PALE, 1.5)
c.line([p.at(-3, -3.6), p.at(3, 3.6)], BLUE, 3)
c.line([p.at(-3, 3.6), p.at(3, -3.6)], RED, 3)
c.text(p.at(1.5, 2.9)[0], p.at(0, 2.9)[1], "−c", 16, BLUE, "mm", bold=True)
c.text(p.at(1.5, -2.9)[0], p.at(0, -2.9)[1], "+c", 16, RED, "mm", bold=True)
c.text(p.at(-0.2, -2.9)[0], p.at(0, -2.9)[1], "mirror images", 14, GREY, "mm")
c.text(290, 370, "size (small to big)", 14, GREY, "ma")
c.text(560, 84, "Energy counted by the clock there: one way has a floor", 15, INK, bold=True)
p = Panel(c, (590, 112, 1050, 360), (-3, 3), (-4, 4))
c.line([p.at(-3, 0), p.at(3, 0)], (190, 190, 190), 1.5)
xs = [-3 + 0.05 * i for i in range(121)]
f = lambda x: 0.9 * 2.0 ** (0.9 * x)
c.line([p.at(x, f(x)) for x in xs if f(x) < 4], BLUE, 3)
c.line([p.at(x, -f(x)) for x in xs if f(x) < 4], RED, 3)
c.text(p.at(1.1, 3.1)[0], p.at(0, 3.1)[1], "−c", 16, BLUE, "mm", bold=True)
c.text(p.at(1.1, -3.1)[0], p.at(0, -3.1)[1], "+c", 16, RED, "mm", bold=True)
c.text(p.at(-1.7, 1.3)[0], p.at(0, 1.3)[1], "levels out: a floor", 14, BLUE, "mm")
c.text(p.at(-1.2, -1.6)[0], p.at(0, -1.6)[1], "falls without end", 14, RED, "mm")
c.text(820, 370, "size (small to big)", 14, GREY, "ma")
save_small(c, "figures/ct3_floor.png")
