#!/usr/bin/env python3
"""Picture 4 for 7.2.12: the arrows T_0(x), T_1(x), ... wind one way when x is off the real line. Needs only Pillow."""
import math, os, sys
from PIL import Image, ImageDraw, ImageFont

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools"))
from figure_save import save_small

S = 2                      # drawn at twice the size, then shrunk, for smooth lines
W, H = 1180, 620
COLS = ["#46327e", "#365c8d", "#277f8e", "#1fa187", "#6cb63a", "#d99a1c"]
GREY, INK = "#999999", "#222222"


def font(size):
    for name in ("DejaVuSans.ttf", "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
                 "/usr/share/fonts/truetype/liberation/LiberationSans-Regular.ttf"):
        try:
            return ImageFont.truetype(name, size * S)
        except OSError:
            pass
    return ImageFont.load_default()


class Canvas:
    """A Pillow drawing with the one method the shared saver calls."""

    def __init__(self):
        self.im = Image.new("RGB", (W * S, H * S), "white")
        self.d = ImageDraw.Draw(self.im)

    def text(self, x, y, s, size=15, fill=INK):
        self.d.text((x * S, y * S), s, font=font(size), fill=fill, anchor="mm")

    def line(self, a, b, fill, w=3):
        self.d.line([(a[0] * S, a[1] * S), (b[0] * S, b[1] * S)], fill=fill, width=w * S)

    def arrow(self, a, b, fill):
        t = math.atan2(b[1] - a[1], b[0] - a[0])
        stop = (b[0] - 11 * math.cos(t), b[1] - 11 * math.sin(t))
        self.line(a, stop, fill, 4)
        tip = [b] + [(b[0] - 17 * math.cos(t + s), b[1] - 17 * math.sin(t + s)) for s in (0.42, -0.42)]
        self.d.polygon([(p * S, q * S) for p, q in tip], fill=fill)

    def arc(self, c, r, t0, t1, fill):
        steps = [t0 + (t1 - t0) * i / 24 for i in range(25)]
        pts = [(c[0] + r * math.cos(t), c[1] - r * math.sin(t)) for t in steps]
        for p, q in zip(pts, pts[1:]):
            self.line(p, q, fill, 2)

    def savefig(self, buf, format="png"):
        self.im.resize((W, H), Image.LANCZOS).save(buf, format=format)


def arrows(x, n=5):
    t = [1 + 0j, x]
    while len(t) <= n:
        t.append(2 * x * t[-1] - t[-2])
    return t


c = Canvas()
c.text(W / 2, 28, "Tₙ(x) as arrows: each step turns by (imaginary part of x) × (a sum of squares, never below 1)", 17)

# left: x off the real line
x = 0.3 + 0.55j
t = arrows(x, 4)
o, scale = (270, 255), 66
c.text(300, 72, "x = 0.3 + 0.55i: every step turns to the left", 15)
c.line((40, o[1]), (560, o[1]), GREY, 1)
for j, a in enumerate(t):
    tip = (o[0] + scale * a.real, o[1] - scale * a.imag)
    c.arrow(o, tip, COLS[j])
    r = 22 / abs(a) / scale + 1
    c.text(o[0] + scale * a.real * r, o[1] - scale * a.imag * r - (12 if j == 0 else 0), f"T{'₀₁₂₃₄₅'[j]}", 15, COLS[j])
c.text(300, 575, "once the winding has begun it can't undo itself, so no arrow shrinks to 0", 14)

# right: x real
x = 0.3
t = arrows(x, 4)
c.text(885, 72, "x = 0.3, real: no turning at all", 15)
for j, a in enumerate(t):
    y = 150 + 78 * j
    c.line((660, y), (1110, y), "#dddddd", 1)
    c.line((885, y - 9), (885, y + 9), GREY, 1)
    c.arrow((885, y), (885 + 175 * a.real, y), COLS[j])
    c.text(1140, y, f"T{'₀₁₂₃₄₅'[j]}", 15, COLS[j])
c.text(885, 575, "the arrows stay on one line, so they can pass through 0: that is a zero", 14)

save_small(c, os.path.join(HERE, "figures", "4-the-arrows-wind-one-way.png"))
print("wrote figures/4-the-arrows-wind-one-way.png")
