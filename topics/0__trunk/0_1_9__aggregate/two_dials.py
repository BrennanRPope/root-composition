"""Draws two-dials.png for page 0.1.9: two numbers composed on two dials as one product, read once.

Rebuild: python3 two_dials.py (needs Pillow only).
"""
import math
import pathlib
import sys

from PIL import Image, ImageDraw, ImageFont

sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small  # noqa: E402

INK, SOFT, RULE = "#222222", "#555555", "#bbbbbb"
BLUE, ORANGE, GREEN = "#3b76b8", "#c96a00", "#2f8a4a"

image = Image.new("RGB", (1000, 1258), "white")
draw = ImageDraw.Draw(image)


def words(x, y, text, size=24, bold=False, color=INK, anchor="la"):
    font = ImageFont.truetype("DejaVuSans-Bold.ttf" if bold else "DejaVuSans.ttf", size)
    draw.text((x, y), text, font=font, fill=color, anchor=anchor)


def place(x, y):
    """Where the point (x, y) goes on the picture."""
    return 90 + x * 255, 640 - y * 255


def arrow(x, y, color):
    (x0, y0), (x1, y1) = place(0, 0), place(x, y)
    angle = math.atan2(y1 - y0, x1 - x0)
    draw.line((x0, y0, x1, y1), fill=color, width=5)
    draw.polygon([(x1, y1)] + [(x1 - 18 * math.cos(angle + s), y1 - 18 * math.sin(angle + s)) for s in (0.4, -0.4)], fill=color)


# On (k, d) = (0, 1): a = 1/2 and b = 2/3 make the product (1 − 1/3, 7/6), which reads (7/6)/(2/3) = 7/4.
a, b = 1 / 2, 2 / 3
top, bottom = a + b, 1 - a * b
value = top / bottom

words(50, 28, "Composing on two dials: one product, read once", 30, bold=True)
words(50, 70, "drawn for k = 0, d = 1", 22, color=SOFT)
draw.line((*place(0, 0), *place(1.35, 0)), fill="#999999", width=2)
draw.line((*place(0, 0), *place(0, 2)), fill="#999999", width=2)
draw.line((*place(1, 0), *place(1, 2)), fill=RULE, width=3)
words(place(1, 0)[0], place(1, 0)[1] + 10, "1", 22, color=SOFT, anchor="ma")
draw.line((*place(bottom, top), *place(1, value)), fill=GREEN, width=3)
arrow(1, a, BLUE)
arrow(1, b, ORANGE)
arrow(bottom, top, GREEN)
x, y = place(1, value)
draw.ellipse((x - 9, y - 9, x + 9, y + 9), fill=GREEN)
words(x + 14, place(1, a)[1], "a = 1/2", color=BLUE, anchor="lm")
words(x + 14, place(1, b)[1], "b = 2/3", color=ORANGE, anchor="lm")
words(place(bottom, top)[0] - 14, place(bottom, top)[1] - 22, "product", bold=True, color=GREEN, anchor="rm")
words(x + 18, y, "a ∘ b = 7/4", bold=True, color=GREEN, anchor="lm")

steps = (("1. Draw each as an arrow", "that ends on the upright line."),
         ("2. Multiply the arrows.", "Nothing is divided, so", "there is always a product."),
         ("3. Read the answer once:", "run along the product's arrow", "to the upright line."))
y = 110
for first, *rest in steps:
    words(560, y, first, bold=True)
    for n, line in enumerate(rest, 1):
        words(560, y + 40 * n, line)
    y += 40 * (len(rest) + 1) + 14
words(560, 480, "(a + b + k·ab) / (1 − d·ab)", 26, bold=True, color=ORANGE)
words(560, 520, "on top: the operation on dial k", 22, color=SOFT)
words(560, 550, "below: 1, less d times a·b", 22, color=SOFT)

draw.line((50, 700, 950, 700), fill=RULE, width=2)
words(50, 720, "Three things can stop, and they are different", 28, bold=True)
words(50, 768, "A pole", bold=True)
words(210, 768, "The product points straight up, so it has no value.")
words(210, 800, "The arrow is fine, and you can go on multiplying.")
words(50, 846, "No undo", bold=True)
words(210, 846, "Its norm 1 + k·a + d·a² is 0. Nothing brings it back.")
words(210, 878, "Not in this drawing. With d = −1, the speed of light is one.")

words(50, 924, "The wall", bold=True)
words(210, 924, "1 + k·a is 0. If it has an undo, that points at no number.")
words(210, 956, "Not in this drawing either: on k = 0 there is no wall.")

draw.line((50, 1008, 950, 1008), fill=RULE, width=2)
words(50, 1028, "One definition, many settings", 28, bold=True)
for n, (dials, setting) in enumerate((("d = 0", "the product stays on the line: the operation itself"),
                                      ("k = 0, d = 1", "turns: tangents, complex numbers"),
                                      ("k = 0, d = −1", "boosts: speeds, pooled opinions"),
                                      ("k = −2, d = 1", "stacked plates, nerve inputs"))):
    words(50, 1078 + 40 * n, dials, bold=True)
    words(290, 1078 + 40 * n, setting)

save_small(image, pathlib.Path(__file__).with_name("two-dials.png"))
