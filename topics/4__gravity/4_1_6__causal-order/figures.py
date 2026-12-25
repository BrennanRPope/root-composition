"""Pictures for 4.1.6 (causal order). Run by hand: python3 figures.py

Drawn with Pillow alone at three times the size and scaled down, then saved through the repo's one 256-colour saver.
"""
import math
import pathlib
import sys

from PIL import Image, ImageDraw, ImageFont

sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small

HERE = pathlib.Path(__file__).parent / "figures"
HERE.mkdir(exist_ok=True)
S = 3
INK, GREY, FAINT = (38, 42, 51), (120, 126, 138), (222, 225, 231)
BLUE, ORANGE, GREEN, RED = (42, 98, 178), (206, 112, 22), (30, 132, 96), (188, 50, 62)
FUTURE, PAST, SIDE = (253, 236, 212), (221, 232, 248), (243, 244, 247)


def font(size, bold=False):
    name = "DejaVuSans-Bold.ttf" if bold else "DejaVuSans.ttf"
    return ImageFont.truetype(f"/usr/share/fonts/truetype/dejavu/{name}", size * S)


class Sheet:
    """A white sheet in pixels, with panels in (place, tick) coordinates, ticks going up."""

    def __init__(self, w, h):
        self.im = Image.new("RGB", (w * S, h * S), "white")
        self.d = ImageDraw.Draw(self.im)
        self.at(0, 0, 1)

    def at(self, ox, oy, unit):
        self.ox, self.oy, self.u = ox, oy, unit

    def p(self, x, t):
        return ((self.ox + x * self.u) * S, (self.oy - t * self.u) * S)

    def line(self, a, b, colour=INK, width=2, dash=None):
        (x0, y0), (x1, y1) = self.p(*a), self.p(*b)
        n = math.hypot(x1 - x0, y1 - y0)
        if not dash:
            self.d.line((x0, y0, x1, y1), fill=colour, width=int(width * S))
            return
        step = dash * S
        for i in range(0, int(n / step) + 1, 2):
            s, e = i * step / n, min((i + 1) * step / n, 1)
            if s < 1:
                self.d.line((x0 + (x1 - x0) * s, y0 + (y1 - y0) * s, x0 + (x1 - x0) * e, y0 + (y1 - y0) * e), fill=colour, width=int(width * S))

    def arrow(self, a, b, colour=INK, width=2, head=9):
        self.line(a, b, colour, width)
        (x0, y0), (x1, y1) = self.p(*a), self.p(*b)
        t = math.atan2(y1 - y0, x1 - x0)
        self.d.polygon([(x1, y1)] + [(x1 - head * S * math.cos(t + k), y1 - head * S * math.sin(t + k)) for k in (.4, -.4)], fill=colour)

    def poly(self, pts, fill):
        self.d.polygon([self.p(*q) for q in pts], fill=fill)

    def dot(self, a, colour=INK, r=6):
        x, y = self.p(*a)
        self.d.ellipse((x - r * S, y - r * S, x + r * S, y + r * S), fill=colour, outline="white", width=S)

    def text(self, a, s, colour=INK, size=14, anchor="mm", bold=False, dx=0, dy=0, back=False):
        x, y = self.p(*a)
        x, y = x + dx * S, y + dy * S
        f = font(size, bold)
        if back:
            b = self.d.textbbox((x, y), s, font=f, anchor=anchor)
            self.d.rectangle((b[0] - 3 * S, b[1] - 2 * S, b[2] + 3 * S, b[3] + 2 * S), fill="white")
        self.d.text((x, y), s, fill=colour, font=f, anchor=anchor)

    def savefig(self, buf, format="png", **_):
        self.im.resize((self.im.width // S, self.im.height // S), Image.LANCZOS).save(buf, format)


def shared_order():
    """The V of one event, and one concurrent event that two frames put on either side of now."""
    s = Sheet(1180, 560)
    s.at(330, 305, 52)
    R = 4.2
    s.poly([(-R, -R), (R, -R), (R, R), (-R, R)], SIDE)
    s.poly([(0, 0), (R, R), (-R, R)], FUTURE)
    s.poly([(0, 0), (R, -R), (-R, -R)], PAST)
    for k in (-1, 1):
        s.line((-R * k, -R), (R * k, R), ORANGE, 2.5)
    s.text((0, 3.35), "e could reach these", ORANGE, 15, bold=True)
    s.text((0, 2.95), "every observer: later", INK, 13)
    s.text((0, -2.95), "these could reach e", BLUE, 15, bold=True)
    s.text((0, -3.35), "every observer: earlier", INK, 13)
    f, g = (2.6, .55), (-.6, 1.9)
    for v, col, lab in ((.45, GREEN, "now, moving right"), (-.2, RED, "now, moving left")):
        s.line((-R, -R * v), (R, R * v), col, 2.5, dash=9)
    s.dot(f, INK)
    s.text(f, "f", size=17, bold=True, dx=14, dy=-12)
    s.dot(g, INK)
    s.text(g, "g", size=17, bold=True, dx=-14, dy=-10)
    s.dot((0, 0), INK, 7)
    s.text((0, 0), "e", size=17, bold=True, dx=-2, dy=-20)
    s.text((-2.95, -.35), "concurrent with e", GREY, 13)
    s.text((3.0, .2), "concurrent with e", GREY, 13)
    s.arrow((-R - .35, -1.2), (-R - .35, 1.2), GREY, 1.5)
    s.text((-R - .75, 0), "ticks", GREY, 13)
    s.arrow((-1.2, -R - .3), (1.2, -R - .3), GREY, 1.5)
    s.text((0, -R - .55), "places", GREY, 13)

    s.at(600, 0, 1)
    rows = [("Which came first, e or g?", INK, 18, True, 90),
            ("A message from e could reach g.", INK, 15, False, 120),
            ("Every observer says e came first.", INK, 15, False, 143),
            ("Which came first, e or f?", INK, 18, True, 215),
            ("No message could go either way.", INK, 15, False, 245),
            ("Green now-line, e's frame moving right:", GREEN, 15, True, 278),
            ("f is below the line, so f was first.", INK, 15, False, 301),
            ("Red now-line, e's frame moving left:", RED, 15, True, 334),
            ("f is above the line, so e was first.", INK, 15, False, 357),
            ("The order everyone shares is exactly", INK, 18, True, 430),
            ("“a message could have made the trip.”", INK, 18, True, 456)]
    for t, col, size, bold, y in rows:
        s.text((30, -y), t, col, size, "lm", bold)
    save_small(s, HERE / "shared_order.png")


def three_changes():
    """The same events under a squeeze and under a kink of each light reading: both keep the order."""
    s = Sheet(1260, 520)
    kink = lambda r: 2 * r if r >= 0 else r
    soft = lambda r: 1.35 * r if r >= 0 else .68 * r
    maps = [("Before", lambda P, M: (P, M), ["squares between light lines", ""], 215),
            ("A squeeze: a change of frame", lambda P, M: (1.5 * P, M / 1.5), ["one side × 1.5, the other ÷ 1.5", "order kept, every step alike"], 630),
            ("A kink on each side", lambda P, M: (soft(P), soft(M)), ["order kept, but steps are not alike:", "the middle has become a special place"], 1045)]
    pts = {"a": (-1, -1), "e": (0, 0), "g": (1, 2), "f": (2, -1)}
    for title, m, notes, ox in maps:
        s.at(ox, 250, 34)

        def q(P, M):
            P, M = m(P, M)
            return ((P - M) / 2 * 1.35, (P + M) / 2 * 1.35)
        corner = [q(0, 0), q(3, 0), q(3, 3), q(0, 3)]
        s.poly(corner, FUTURE)
        s.poly([q(0, 0), q(-3, 0), q(-3, -3), q(0, -3)], PAST)
        for i in range(-3, 4):
            w = 3 if i == 0 else 1.2
            col = ORANGE if i == 0 else (176, 181, 191)
            for a, b in ((-3, 0), (0, 3)):
                s.line(q(i, a), q(i, b), col, w)
                s.line(q(a, i), q(b, i), col, w)
        for name, (P, M) in pts.items():
            s.dot(q(P, M), INK, 6)
            s.text(q(P, M), name, size=15, bold=True, dx=0, dy=-16, back=True)
        s.at(ox, 0, 1)
        s.text((0, -36), title, INK, 17, bold=True)
        for i, n in enumerate(notes):
            s.text((0, -455 - 22 * i), n, INK, 14)
    save_small(s, HERE / "three_changes.png")


def log_and_signals():
    """Three nodes, the messages that were sent, and what a signal could have reached."""
    s = Sheet(1180, 560)
    s.at(120, 490, 62)
    top = 6.9
    e = (0, 1)
    s.poly([e, (top - 1, top), (0, top)], FUTURE)
    s.line(e, (top - 1, top), ORANGE, 2.5)
    names = {0: "node A", 3: "node B", 6: "node C"}
    for x, n in names.items():
        s.line((x, 0), (x, top), GREY, 2)
        s.text((x, -.35), n, INK, 15, bold=True)
    events = {"a1": (0, 1), "a2": (0, 3.2), "b1": (3, 1.6), "b2": (3, 4.9), "b3": (3, 6.2), "c1": (6, 2.6), "c2": (6, 5.7)}
    s.arrow(events["b1"], (5.93, 5.6), BLUE, 2.5)
    s.arrow(events["a2"], (2.93, 6.13), BLUE, 2.5)
    # one frame's now: a straight tilted line
    now = lambda x: 3.75 + .28 * x
    s.line((-.6, now(-.6)), (7.1, now(7.1)), GREEN, 2.5, dash=9)
    s.text((6.15, 5.05), "one observer's now", GREEN, 13, anchor="lm", bold=True)
    for n, p in events.items():
        s.dot(p, INK, 7)
        s.text(p, n, size=14, bold=True, dx=-20 if p[0] == 0 else 20, dy=0, back=True)
    s.at(620, 0, 1)
    rows = [("The log knows only messages sent.", BLUE, 18, True, 90),
            ("Blue arrows: a2 to b3, b1 to c2.", INK, 15, False, 120),
            ("The log can't say how a1 and b2 are ordered.", INK, 15, False, 143),
            ("Signals say what could have been sent.", ORANGE, 18, True, 215),
            ("b2 lies in a1's V, so a signal could have made it.", INK, 15, False, 245),
            ("Every observer puts a1 first.", INK, 15, False, 268),
            ("The log's order always sits inside this one.", INK, 15, False, 291),
            ("An observer's now is a consistent cut.", GREEN, 18, True, 363),
            ("No arrow, and no signal, goes from above the", INK, 15, False, 393),
            ("green line to below it: every event under it", INK, 15, False, 416),
            ("has its whole past under it too.", INK, 15, False, 439)]
    for t, col, size, bold, y in rows:
        s.text((30, -y), t, col, size, "lm", bold)
    save_small(s, HERE / "log_and_signals.png")


shared_order()
three_changes()
log_and_signals()
