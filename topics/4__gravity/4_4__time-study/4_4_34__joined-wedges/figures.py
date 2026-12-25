"""Pictures for page 4.4.34, drawn with Pillow alone. Run checks.py first (it writes results.json)."""
import json
import pathlib
import sys
from math import exp, log
import joined as jw

sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from draw_small import BLUE, GREEN, GREY, INK, ORANGE, PALE, RED, Canvas, Panel
from figure_save import save_small

FAINT = (196, 211, 231)


def spot(p):
    return jw.rapidity(p), 0.5 * log(jw.size(p))


# ---- jf1: signals before and after joining
c = Canvas(1080, 620)
c.text(30, 18, "Joining the wedges: a signal now crosses every one", 22, bold=True)
c.text(30, 50, "Across: place. Up: age since the beginning, each tick a doubling-like step, so that light always runs at 45 degrees.", 14, GREY)
for col, (k, lab) in enumerate(((0, "Before: strands run along the wedge edges"), (1, "After: each event aims one wedge further"))):
    x0 = 30 + 525 * col
    c.text(x0, 82, lab, 15, INK, bold=True)
    p = Panel(c, (x0, 108, x0 + 500, 560), (-1.45, 3.4), (0.45, 4.834))
    rule = jw.Rule(jw.BASES[1], k)
    for n in range(-1, 4):
        p.line([n * jw.W] * 2, [0.45, 4.834], (214, 180, 180), 2)
    evs = [e for e in jw.events(1.6, 26, 3.6) if -1.45 < jw.rapidity(e) < 3.4]
    for e in evs:
        if jw.size(e) > 170:
            continue
        for f in rule.outgoing(e):
            a, b = spot(e), spot(f)
            if p.inside(*a) and p.inside(*b):
                p.line([a[0], b[0]], [a[1], b[1]], FAINT, 1)
    p.dots([spot(e)[0] for e in evs], [spot(e)[1] for e in evs], 1.5, BLUE)
    start = (2, 0)
    s = spot(start)
    t = min(3.4 - s[0], 4.834 - s[1])
    p.line([s[0], s[0] + t], [s[1], s[1] + t], ORANGE, 3)
    path, e = [s], start
    while p.inside(*spot(e)):
        path.append(spot(e))
        e = jw.add(e, rule.right(e))
    p.line([a for a, _ in path], [b for _, b in path], RED, 3)
    p.dots([a for a, _ in path], [b for _, b in path], 5, RED)
c.text(30, 574, "Orange: light. Red: the log's signal. Pink lines: wedge edges, where new strands start.", 14)
c.text(30, 594, "Per wedge, the signal takes the age up by a ratio of Fibonacci numbers, 3, then 8/3, 21/8 for longer strands; light takes 2.618.", 14, GREY)
save_small(c, "figures/jf1_joined.png")

# ---- jf2: ties
R = json.load(open("results.json"))
c = Canvas(1060, 560)
c.text(30, 18, "How strongly a stretch is tied to the rest, against how wide it is", 21, bold=True)
c.text(30, 48, "Dots: the cheapest cut through the history at age 60. Lines: worked out from the rule alone, nothing fitted.", 14, GREY)
p = Panel(c, (90, 90, 740, 480), (0, 4.2), (0, 720))
p.ticks([(i, str(i)) for i in range(5)], [(i, str(i)) for i in range(0, 701, 100)], "gap between the two places (rapidity; one wedge is 0.96)", "tie, in strands")
for key, marks, k, col in (("two", 2, 1, GREEN), ("one", 1, 1, BLUE), ("unjoined", 1, 0, RED)):
    if k:
        rule = jw.Rule(jw.BASES[marks], k)
        xs = [i / 10 for i in range(1, 42)]
        p.line(xs, [jw.expected(rule, -x / 2, x / 2, 60, 1 / 300)[0] for x in xs], col, 2)
    for row in R[key]:
        p.dots(R["gaps"], [t for t, _ in row], 5, col)
c.text(760, 105, "Joined, two marks a\nwedge: follows the gap\nfurther", 15, GREEN)
c.text(760, 235, "Joined, one mark a\nwedge: follows the gap\nto 1.5, then sticks", 15, BLUE)
c.text(760, 420, "Not joined: never\nfollows the gap past\none wedge", 15, RED)
c.text(30, 528, "Where the dots leave their line, the cheapest cut has found a wedge edge and runs down it to the beginning.", 14)
save_small(c, "figures/jf2_ties.png")
