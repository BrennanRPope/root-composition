"""A small drawing kit on Pillow alone, for figure scripts that do without matplotlib: a Canvas and a Panel with axes.

A Canvas has a savefig method, so the one shared saver takes it: save_small(canvas, path) from tools/figure_save.py.
A figure script reaches this file the same way it reaches the saver (CONTRIBUTING.md, "How to add a topic", step 4).
"""
from PIL import Image, ImageDraw, ImageFont

INK, GREY, PALE = (40, 44, 52), (130, 136, 146), (226, 229, 234)
BLUE, ORANGE, GREEN, RED, VIOLET = (42, 98, 175), (222, 121, 28), (46, 139, 87), (196, 52, 52), (122, 82, 168)
S = 2


def font(size, bold=False):
    try:
        return ImageFont.truetype("DejaVuSans-Bold.ttf" if bold else "DejaVuSans.ttf", size * S)
    except OSError:
        return ImageFont.load_default(size * S)


class Canvas:
    """A page drawn at twice the size and shrunk when saved, so lines come out smooth."""

    def __init__(self, w, h):
        self.im = Image.new("RGB", (w * S, h * S), "white")
        self.d = ImageDraw.Draw(self.im)

    def savefig(self, buf, format="png"):
        self.im.resize((self.im.width // S, self.im.height // S), Image.LANCZOS).save(buf, format=format)

    def text(self, x, y, t, size=15, fill=INK, anchor="la", bold=False):
        self.d.multiline_text((x * S, y * S), t, font=font(size, bold), fill=fill, anchor=anchor, spacing=5 * S)

    def line(self, pts, fill=INK, w=2):
        self.d.line([(x * S, y * S) for x, y in pts], fill=fill, width=int(w * S), joint="curve")

    def dot(self, x, y, r=3, fill=INK):
        self.d.ellipse([(x - r) * S, (y - r) * S, (x + r) * S, (y + r) * S], fill=fill)

    def poly(self, pts, fill=None, outline=None, w=2):
        if fill:
            self.d.polygon([(x * S, y * S) for x, y in pts], fill=fill)
        if outline:
            self.line(list(pts) + [pts[0]], outline, w)


class Panel:
    """A box on the canvas with its own axes."""

    def __init__(self, c, box, xr, yr, frame=True):
        self.c, self.b, self.xr, self.yr = c, box, xr, yr
        if frame:
            x0, y0, x1, y1 = box
            c.poly([(x0, y0), (x1, y0), (x1, y1), (x0, y1)], outline=PALE, w=1.5)

    def at(self, x, y):
        x0, y0, x1, y1 = self.b
        return (x0 + (x - self.xr[0]) / (self.xr[1] - self.xr[0]) * (x1 - x0), y1 - (y - self.yr[0]) / (self.yr[1] - self.yr[0]) * (y1 - y0))

    def inside(self, x, y):
        return self.xr[0] <= x <= self.xr[1] and self.yr[0] <= y <= self.yr[1]

    def dots(self, xs, ys, r=3, fill=INK):
        for x, y in zip(xs, ys):
            if self.inside(x, y):
                self.c.dot(*self.at(x, y), r, fill)

    def line(self, xs, ys, fill=INK, w=2):
        self.c.line([self.at(x, y) for x, y in zip(xs, ys)], fill, w)

    def ticks(self, xt, yt, xl=None, yl=None):
        x0, y0, x1, y1 = self.b
        for v, s in xt:
            self.c.text(self.at(v, self.yr[0])[0], y1 + 7, s, 13, GREY, "ma")
        for v, s in yt:
            y = self.at(self.xr[0], v)[1]
            self.c.line([(x0, y), (x1, y)], PALE, 1)
            self.c.text(x0 - 8, y, s, 13, GREY, "rm")
        if xl:
            self.c.text((x0 + x1) / 2, y1 + 28, xl, 14, INK, "ma")
        if yl:
            self.c.text(x0, y0 - 24, yl, 14, INK, "la")
