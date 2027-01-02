"""Draws event-in-the-middle.png for page 0.1.9: one entry added at the end of a log takes an event out of its middle.

Rebuild: python3 event_in_the_middle.py (needs Pillow only).
"""
import pathlib
import sys

from PIL import Image, ImageDraw, ImageFont

sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small  # noqa: E402

INK, SOFT, MARK = "#222222", "#555555", "#b35c00"
BEFORE, EVENT, AFTER = "#ededed", "#f5b06b", "#9cc1e8"
WIDE, HIGH, GAP, LEFT = 128, 70, 12, 50

image = Image.new("RGB", (1000, 1010), "white")
draw = ImageDraw.Draw(image)


def words(x, y, text, size=24, bold=False, color=INK, anchor="la"):
    font = ImageFont.truetype("DejaVuSans-Bold.ttf" if bold else "DejaVuSans.ttf", size)
    draw.text((x, y), text, font=font, fill=color, anchor=anchor)


def start_of(place):
    return LEFT + place * (WIDE + GAP) + (20 if place > 2 else 0)


def card(place, y, text, color, undone=False):
    """One part of the log. An undone part is drawn as an outline in its own color, with an arrow back."""
    x = start_of(place)
    draw.rectangle((x, y, x + WIDE, y + HIGH), fill="white" if undone else color, outline=color if undone else INK, width=6 if undone else 2)
    words(x + WIDE / 2, y + HIGH / 2, text, 22, anchor="mm")
    if undone:
        draw.line((x + 14, y + HIGH + 16, x + WIDE - 14, y + HIGH + 16), fill=INK, width=3)
        draw.polygon([(x + 14, y + HIGH + 16), (x + 28, y + HIGH + 8), (x + 28, y + HIGH + 24)], fill=INK)


def frame(first, last, y, text):
    x0, x1 = start_of(first) - 7, start_of(last) + WIDE + 7
    draw.line((x0, y + 10, x0, y, x1, y, x1, y + 10), fill=MARK, width=3)
    words((x0 + x1) / 2, y - 8, text, 22, color=MARK, anchor="ms")


words(50, 28, "Taking an event out of the middle of a log", 30, bold=True)
words(50, 82, "Order matters: add one entry at the end", 26, bold=True)
words(50, 120, "Walk back past the event, then on again without it.")
for place, (text, color, undone) in enumerate((("before", BEFORE, False), ("event", EVENT, False), ("after", AFTER, False),
                                               ("after", AFTER, True), ("event", EVENT, True), ("after", AFTER, False))):
    card(place, 212, text, color, undone)
frame(3, 5, 196, "the new entry")
words(50, 330, "An arrow marks a part undone. The four in the middle cancel:", 22, color=SOFT)
card(0, 374, "before", BEFORE)
card(1, 374, "after", AFTER)
words(start_of(2) + 10, 409, "is what the log now comes to", 24, anchor="lm")
words(50, 476, "You need the event and what came after it.", 24, bold=True)

draw.line((50, 536, 950, 536), fill="#bbbbbb", width=2)
words(50, 562, "Order doesn't matter: the event undone is enough", 26, bold=True)
for place, (text, color, undone) in enumerate((("before", BEFORE, False), ("event", EVENT, False), ("after", AFTER, False), ("event", EVENT, True))):
    card(place, 656, text, color, undone)
frame(3, 3, 640, "the new entry")
words(50, 774, "You need only the event.", 24, bold=True)

draw.line((50, 834, 950, 834), fill="#bbbbbb", width=2)
words(50, 860, "The log keeps its history", 26, bold=True)
words(50, 900, "An entry is added, and none is erased.")
words(50, 950, "What came before the event is never needed.", 22, color=SOFT)

save_small(image, pathlib.Path(__file__).with_name("event-in-the-middle.png"))
