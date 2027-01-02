"""Draws one_undo.png for page 0.1.8: what an undo takes off, and why an undo from both sides is the only one.

Rebuild: python3 one_undo.py (needs Pillow only).
"""
import pathlib
import sys

from PIL import Image, ImageDraw, ImageFont

sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small  # noqa: E402

INK, SOFT = "#222222", "#555555"
GREY, BLUE, RED, ORANGE, GREEN = "#ededed", "#9cc1e8", "#f4b6b0", "#f5b06b", "#dbe9d8"


def font(size, bold=False):
    return ImageFont.truetype("DejaVuSans-Bold.ttf" if bold else "DejaVuSans.ttf", size)


image = Image.new("RGB", (1000, 900), "white")
draw = ImageDraw.Draw(image)


def words(x, y, text, size=22, bold=False, color=INK, anchor="la"):
    draw.text((x, y), text, font=font(size, bold), fill=color, anchor=anchor)


def box(x0, y0, x1, y1, color, text, size=24):
    draw.rectangle((x0, y0, x1, y1), fill=color, outline=INK, width=2)
    words((x0 + x1) / 2, (y0 + y1) / 2, text, size, anchor="mm")


words(50, 30, "What the undo takes off", 30, bold=True)
# A square of side 1 widened by a, with the strip b taken off the top: (1 + a)(1 + b) = 1, here a = 1/2 and b = -1/3.
side, left, top = 240, 50, 100
wide, cut = side / 2, side / 3
box(left, top + cut, left + side, top + side, GREY, "what is left", 22)
box(left + side, top + cut, left + side + wide, top + side, BLUE, "a")
box(left, top, left + side, top + cut, RED, "b, taken off", 22)
box(left + side, top, left + side + wide, top + cut, ORANGE, "corner", 22)
words(470, 110, "Compose a with its undo b", 26)
words(470, 145, "and you are back at the start:", 26)
words(470, 200, "a + b + corner = 0", 30, bold=True, color="#b35c00")
words(470, 262, "So b takes off a, and the corner", 26)
words(470, 297, "that the two make as well.", 26)
words(50, 362, "What is left has the size of the square you began with.", 20, color=SOFT)

words(50, 430, "Why there is only one", 30, bold=True)
words(50, 482, "Say b cancels a from the front, and c cancels it from the back.", 24)
words(50, 516, "Put the three in a row and bracket them both ways.", 24)
for y, pair, result in ((580, 0, "c is left"), (700, 1, "b is left")):
    for i, (name, color) in enumerate((("b", RED), ("a", BLUE), ("c", GREEN))):
        box(70 + 110 * i, y, 170 + 110 * i, y + 64, color, name, 28)
    x0 = 62 + 110 * pair
    draw.rectangle((x0, y - 9, x0 + 226, y + 73), outline="#b35c00", width=5)
    words(430, y + 32, "these two cancel, so", 24, anchor="lm")
    words(700, y + 32, result, 24, bold=True, anchor="lm")
words(50, 812, "It is the same row, so b and c are the same.", 26, bold=True)
words(50, 852, "All it asks is that the three group, and that the start changes nothing.", 20, color=SOFT)

save_small(image, pathlib.Path(__file__).with_name("one_undo.png"))
