"""The picture for 5.1.1.1 (links that tick): the demands and what they leave, each with its shape and its equation. Run by hand: python3 figures.py (needs Pillow)."""
import math
import pathlib
import sys

sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from draw_small import Canvas
from figure_save import save_small
HERE = pathlib.Path(__file__).parent / "figures"
HERE.mkdir(exist_ok=True)
O, B, INK, SOFT, GREY = (244, 114, 48), (37, 125, 224), (11, 11, 11), (95, 94, 90), (168, 166, 159)
PALE_O, PALER_O, PALE_B, PALER_B = (251, 211, 189), (253, 238, 229), (200, 222, 247), (226, 238, 251)

TOP, ROW, UNIT = 92, 212, 84
page = Canvas(1000, TOP + 5 * ROW + 16)
page.text(36, 20, "If links tick by the clocks' rules, one number is left", 25, INK, bold=True)
page.text(36, 56, "Orange: the link. Assumed here, and adopted nowhere: that links tick, and that they read links alone.", 15, SOFT)


class Row:
    """One step: a shape on the left, in units of UNIT round its middle, and its words and equation on the right."""

    def __init__(self, number, title, equation, words):
        y = TOP + ROW * number; self.x, self.y = 200, y + ROW / 2
        page.line([(36, y), (964, y)], (222, 220, 214), 1)
        page.text(400, y + 20, title, 18, INK, bold=True)
        page.text(400, y + 54, equation, 18, B)
        page.text(400, y + 88 + 26 * equation.count("\n"), words, 15, SOFT)

    def at(self, p): return self.x + UNIT * p[0], self.y - UNIT * p[1]
    def line(self, points, color, w): page.line([self.at(p) for p in points], color, w)
    def area(self, points, fill, edge=None, w=1): page.poly([self.at(p) for p in points], fill, edge, w)
    def box(self, x, y, wide, high, fill, edge=None): self.area([(x, y), (x + wide, y), (x + wide, y + high), (x, y + high)], fill, edge)
    def dot(self, p, r=7, color=INK): page.dot(*self.at(p), r, color)
    def words(self, x, y, text, color=SOFT, size=13, anchor="mm"): page.text(*self.at((x, y)), text, size, color, anchor)

    def arrow(self, p, q, color, w=2.5, head=.13):
        far = math.hypot(q[0] - p[0], q[1] - p[1]); u = ((q[0] - p[0]) / far, (q[1] - p[1]) / far); neck = (q[0] - head * u[0], q[1] - head * u[1])
        self.line([p, neck], color, w); self.area([q, (neck[0] - .55 * head * u[1], neck[1] + .55 * head * u[0]), (neck[0] + .55 * head * u[1], neck[1] - .55 * head * u[0])], color)

    def link(self, a, b):
        self.line([a, b], O, 7); self.dot(a); self.dot(b)


# 1. Own zero: two dials, each with its old mark (grey) and its new one, and the link between them.
r = Row(0, "1. Every point has a zero of its own", "link + (zero at its end − zero at its start)", "New zeros add the same to what a link read, reads and will read.\nThe rule mustn't notice.")
r.line([(-.5, 0), (.5, 0)], O, 7)
for x, turned in ((-1.05, 50), (1.05, -35)):
    r.dot((x, 0), 46, GREY); r.dot((x, 0), 44, (255, 255, 255))
    for angle, color, w in ((0, GREY, 4), (turned, INK, 6)):
        u = (math.sin(math.radians(angle)), math.cos(math.radians(angle))); r.line([(x + .5 * u[0], .5 * u[1]), (x + .32 * u[0], .32 * u[1])], color, w)
    r.words(x, -.76, "its zero, turned")

# 2. Own motion: one link's reading at three ticks. Dashed: as it went. Blue: the pull.
r = Row(1, "2. It goes on as it went", "next = 2·now − before + pull", "A steady drift of the zeros goes unnoticed too. So the value\nbefore comes in only here, and all the rest is the pull.")
for x, high, color, name in ((-1.2, .5, O, "before"), (0, 1, O, "now"), (1.2, 1.5, PALE_O, "next")):
    r.box(x - .2, -.8, .4, high, color); r.words(x, -.97, name)
r.box(1, .7, .4, .3, B); r.words(.72, .85, "pull", B)
slant = lambda x: -.3 + .5 * (x + 1.2) / 1.2
for k in range(14):
    x = -1.6 + .236 * k; r.line([(x, slant(x)), (x + .13, slant(x + .13))], SOFT, 1.5)

# 3. Hidden order: one table. Rows first (orange), then the column; or columns first (blue), then the row.
r = Row(2, "3. Nobody can tell which came first", "pull (A + B) = pull (A) + pull (B)", "Tick the rows and then the column, or the columns and then\nthe row: one answer. A bent pull gives two, so this one is straight.")
for i in range(3):
    for j in range(3): r.box(-.95 + .42 * i, -.34 + .42 * j, .37, .37, PALER_O, GREY)
for k in range(3):
    r.arrow((.37, -.155 + .42 * k), (.8, -.155 + .42 * k), O); r.arrow((-.765 + .42 * k, -.39), (-.765 + .42 * k, -.76), B)
r.box(.86, -.34, .3, 1.21, PALE_O); r.box(-.95, -1.07, 1.21, .27, PALE_B)
r.arrow((1.01, -.39), (1.01, -.76), B); r.arrow((.31, -.935), (.83, -.935), O); r.dot((1.01, -.935), 12)

# 4. The four squares of a link in three directions, and one way round.
a, b, SIDES = (-.62, 0), (.62, 0), ((0, .98), (0, -.98), (.74, .46), (-.74, -.46))
plus = lambda p, d, k=1: (p[0] + k * d[0], p[1] + k * d[1])
r = Row(3, "4. Only the ways round a link can pull on it", "pull = sum of  weight × (way round − link)", "Near links only, and new zeros unnoticed. Of 13 numbers in\nthree directions, 4 are left, one for each square at the link.")
for d in SIDES: r.area([a, b, plus(b, d), plus(a, d)], PALER_B)
for d in SIDES: r.line([a, plus(a, d), plus(b, d), b], GREY, 2)
up = SIDES[0]
r.arrow(plus(a, up, .1), plus(a, up), B, 4); r.arrow(plus(a, up), plus(b, up), B, 4); r.arrow(plus(b, up), plus(b, up, .1), B, 4)
r.link(a, b); r.words(0, .76, "a way round", B)

# 5. The four pulls alike.
r = Row(4, "5. No direction is special", "next = 2·now − before\n            + strength × sum of (way round − link)", "Turn the grid, or hold it to a mirror: the four weights are one.\nThese are light's own equations on a grid, with no charges\n(known). One number is left, the strength.")
for d in SIDES: r.line([a, plus(a, d), plus(b, d), b], (150, 190, 235), 2)
for d in SIDES: r.arrow(plus((0, 0), d, .1), plus((0, 0), d, .84), B, 4, .17)
r.link(a, b)
save_small(page, HERE / "lt1_what_the_demands_leave.png")
