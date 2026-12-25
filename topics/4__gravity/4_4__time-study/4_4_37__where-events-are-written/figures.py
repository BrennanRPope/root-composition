"""Pictures for page 4.4.37, drawn with Pillow alone. Run checks.py first (it writes results.json)."""
import json
import pathlib
import sys
import numpy as np
from accounts import ONE, Accounts

sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from draw_small import BLUE, GREEN, GREY, INK, ORANGE, PALE, RED, Canvas, Panel
from figure_save import save_small


def shade(f):
    """Pale when an account has just split, deep when it is about to."""
    a, b = (214, 228, 245), (32, 84, 160)
    return tuple(int(p + (q - p) * f) for p, q in zip(a, b))


# ---- we1: a small history, coloured by how full each account is


def fullness(rows):
    out = []
    for t in range(rows + 1):
        h = Accounts(1, 14, [0.5], [0], 0, t)
        out.append((h.room / ONE - 1, h.cum[t] if t else None))
    return out


c = Canvas(1080, 600)
c.text(30, 18, "Each event keeps an account, and splits when it has room for two", 21, bold=True)
c.text(30, 50, "Up is later. Pale: the account has just been shared. Deep: nearly full. Orange rings: a new event.", 14, GREY)
rows, y0, dy, dx = 12, 560, 40, 46
hist = fullness(rows)
cx = 540
for t, (f, cum) in enumerate(hist):
    n = len(f)
    xs = [cx + (i - (n - 1) / 2) * dx for i in range(n)]
    y = y0 - t * dy
    if t:
        for k in range(len(cum) - 1):
            first, last = k + int(cum[k]), k + int(cum[k + 1])
            keep = t % 2 == 1
            c.line([(old[k], y + dy), (xs[first], y)], BLUE if keep else PALE, 2.6 if keep else 1.4)
            c.line([(old[k + 1], y + dy), (xs[last], y)], PALE if keep else BLUE, 1.4 if keep else 2.6)
            if last > first:
                for j in (first, last):
                    c.dot(xs[j], y, 14, ORANGE)
    old = xs
for t, (f, cum) in enumerate(hist):
    n = len(f)
    for i in range(n):
        c.dot(cx + (i - (n - 1) / 2) * dx, y0 - t * dy, 10, shade(min(1, max(0, f[i]))))
c.text(30, 480, "Blue strands carry\nthe account: right,\nthen left, by turns,\nso it stays in place.", 14, INK)
save_small(c, "figures/we1_accounts.png")

# ---- we2: even growth against waves, and the bends
r = json.load(open("results.json"))
c = Canvas(1080, 500)
c.text(30, 18, "Space grows evenly, and bends only where content is", 21, bold=True)
c.text(30, 50, "Left: events at one place. Right: every dot is one patch between light rays; the line is the rule, nothing fitted.", 14, GREY)
p = Panel(c, (70, 100, 510, 420), (0, 1400), (30, 135))
for v in (40, 80, 120):
    c.line([p.at(0, v), p.at(1400, v)], PALE, 1)
    c.text(62, p.at(0, v)[1], str(v), 13, GREY, "rm")
c.line([p.at(20 * i, v) for i, v in enumerate(r["wave"])], ORANGE, 2.5)
c.line([p.at(20 * i, v) for i, v in enumerate(r["count"])], BLUE, 3)
c.text(290, 430, "rows", 14, GREY, "ma")
c.text(500, 335, "blue: accounts filled the way splitting leaves them\norange: as often nearly full as nearly empty, so\nevents split in waves", 13, INK, "ra")
p = Panel(c, (610, 100, 1050, 420), (-0.5, 0.05), (-0.55, 0.1))
for v in (-0.4, -0.2, 0):
    c.line([p.at(-0.5, v), p.at(0.05, v)], PALE, 1)
    c.text(602, p.at(0, v)[1], f"{v:.1f}", 13, GREY, "rm")
c.line([p.at(-0.5, -0.5), p.at(0.05, 0.05)], INK, 1.5)
for k, col in (("even", BLUE), ("clump", RED), ("none", GREEN)):
    for a, b in r["dots"][k]:
        c.dot(*p.at(a, b), 4, col)
c.text(830, 430, "minus two times the pull times the turns inside", 14, GREY, "ma")
c.text(620, 108, "bend", 14, GREY)
c.text(850, 330, "green: nothing there", 13, GREEN)
c.text(850, 350, "blue: content everywhere", 13, BLUE)
c.text(850, 370, "red: on a clump", 13, RED)
save_small(c, "figures/we2_even_and_bent.png")
