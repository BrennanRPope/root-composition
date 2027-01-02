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


image = Image.new("RGB", (1000, 970), "white")
draw = ImageDraw.Draw(image)


def words(x, y, text, size=22, bold=False, color=INK, anchor="la"):
    draw.text((x, y), text, font=font(size, bold), fill=color, anchor=anchor)


def box(x0, y0, x1, y1, color, text, size=24):
    draw.rectangle((x0, y0, x1, y1), fill=color, outline=INK, width=2)
    words((x0 + x1) / 2, (y0 + y1) / 2, text, size, anchor="mm")


def bracket(x0, x1, y, tip):
    """A flat bracket from x0 to x1 at height y, with its two ends reaching to tip."""
    draw.line((x0, tip, x0, y, x1, y, x1, tip), fill=INK, width=2)


words(50, 30, "What the undo takes off", 30, bold=True)
# A square of side 1 widened by a, with the strip b taken off the top: (1 + a)(1 + b) = 1, here a = 1/2 and b = -1/3.
# a is the whole right column (1/2), b the strip over the old square (1/3), their corner 1/6, and the two lower boxes make 1 again.
side, left, top = 240, 50, 130
wide, cut = side / 2, side / 3
box(left, top + cut, left + side, top + side, GREY, "")
box(left + side, top + cut, left + side + wide, top + side, BLUE, "")
box(left, top, left + side, top + cut, RED, "b, taken off", 22)
box(left + side, top, left + side + wide, top + cut, ORANGE, "corner", 22)
bracket(left + side + 2, left + side + wide - 2, top - 12, top - 4)
words(left + side + wide / 2, top - 18, "a, put on", 22, anchor="ms")
bracket(left + 2, left + side + wide - 2, top + side + 14, top + side + 6)
words(left + (side + wide) / 2, top + side + 22, "what is left: both lower boxes", 22, anchor="ma")
words(470, 130, "Compose a with its undo b", 26)
words(470, 165, "and you are back at the start:", 26)
words(470, 220, "a + b + corner = 0", 30, bold=True, color="#b35c00")
words(470, 282, "The strip b and the corner together", 26)
words(470, 317, "take off as much as a put on.", 26)
words(50, 432, "What is left is as big as the square you began with.", 20, color=SOFT)

words(50, 500, "Why there is only one", 30, bold=True)
words(50, 552, "Say b cancels a from the front, and c cancels it from the back.", 24)
words(50, 586, "Put the three in a row and bracket them both ways.", 24)
for y, pair, result in ((650, 0, "c is left"), (770, 1, "b is left")):
    for i, (name, color) in enumerate((("b", RED), ("a", BLUE), ("c", GREEN))):
        box(70 + 110 * i, y, 170 + 110 * i, y + 64, color, name, 28)
    x0 = 62 + 110 * pair
    draw.rectangle((x0, y - 9, x0 + 226, y + 73), outline="#b35c00", width=5)
    words(430, y + 32, "these two cancel, so", 24, anchor="lm")
    words(700, y + 32, result, 24, bold=True, anchor="lm")
words(50, 882, "It is the same row, so b and c are the same.", 26, bold=True)
words(50, 922, "All it asks is that the three group, and that the start changes nothing.", 20, color=SOFT)

save_small(image, pathlib.Path(__file__).with_name("one_undo.png"))
