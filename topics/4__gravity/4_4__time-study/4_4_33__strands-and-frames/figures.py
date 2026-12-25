"""Pictures for page 4.4.33, drawn with Pillow alone through tools/draw_small.py."""
import pathlib
import sys
from math import cosh, exp, sinh
import strands as st

sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from draw_small import BLUE, GREEN, GREY, INK, ORANGE, RED, Canvas, Panel
from figure_save import save_small

PALEBLUE = (170, 195, 226)


def place(p, eta=0.0):
    u, v = st.light(p)
    u, v = u * exp(eta), v * exp(-eta)
    return (u - v) / 2, (u + v) / 2


def arrow(c, p, x0, t0, x1, t1, col, w=4):
    (a, b), (d, e) = p.at(x0, t0), p.at(x1, t1)
    c.line([(a, b), (d, e)], col, w)
    n = ((d - a) ** 2 + (e - b) ** 2) ** .5
    ux, uy = (d - a) / n, (e - b) / n
    c.poly([(d + 6 * ux, e + 6 * uy), (d - 12 * ux - 8 * uy, e - 12 * uy + 8 * ux), (d - 12 * ux + 8 * uy, e - 12 * uy - 8 * ux)], fill=col)


# ---- sf1: a number can be the same for everyone, an arrow can't
c = Canvas(1060, 560)
c.text(30, 18, "A number can look the same to everyone. An arrow can't.", 22, bold=True)
c.text(30, 50, "One history on the golden grid, seen by two observers. Dots: events. Lines: strands. Orange: the strands' average direction.", 14, GREY)
for k, (eta, lab) in enumerate(((0.0, "The frame where strands balance left and right"), (1.0, "A faster observer: same number of dots, longer slanted strands"))):
    x0 = 30 + 510 * k
    c.text(x0, 82, lab, 14, INK)
    p = Panel(c, (x0, 108, x0 + 490, 500), (-6.2, 6.2), (-4.96, 4.96))
    evs = [(a, b) for a in range(-30, 31) for b in range(-30, 31)]
    for q in evs:
        X, T = place(q, eta)
        if not p.inside(X, T):
            continue
        for s in (-1, 1):
            X1, T1 = place(st.add(q, st.unit(s)), eta)
            if p.inside(X1, T1):
                c.line([p.at(X, T), p.at(X1, T1)], PALEBLUE, 1.3)
    xs = [place(q, eta) for q in evs]
    p.dots([x for x, t in xs], [t for x, t in xs], 3.6, BLUE)
    L = 2.2
    arrow(c, p, 0, 0, L * sinh(eta), L * cosh(eta), ORANGE, 5)
c.text(30, 516, "Counting events only needs a number per region, so it can be fair. Strands that lead from event to event always add up to an arrow.", 14)
save_small(c, "figures/sf1_number_and_arrow.png")

# ---- sf2: near light speed with two strands in and two out
c = Canvas(1060, 640)
c.text(30, 18, "Two strands in and two out, and signals as near light speed as you like", 21, bold=True)
c.text(30, 48, "Every event rides one circuit. Most ride the slow one (blue). One in 144 rides a faster one (red). One in 15 million rides a faster one still, and so on.", 14, GREY)
p = Panel(c, (30, 80, 770, 610), (-20, 20), (-3, 25.65))
evs = [(a, b) for a in range(-45, 60) for b in range(-45, 60) if p.inside(*place((a, b)))]
for q in evs:
    if st.level(q) == 1:
        for s in (-1, 1):
            r = st.next_event(q, 1, s)
            if p.inside(*place(r)):
                c.line([p.at(*place(q)), p.at(*place(r))], (205, 219, 238), 1)
p.dots([place(q)[0] for q in evs], [place(q)[1] for q in evs], 1.6, BLUE)
for q in evs:
    if st.level(q) == 3:
        for s in (-1, 1):
            a, b = place(q), place(st.next_event(q, 3, s))
            steps = [i / 400 for i in range(401)]
            pts = [(a[0] + g * (b[0] - a[0]), a[1] + g * (b[1] - a[1])) for g in steps]
            pts = [z for z in pts if p.inside(*z)]
            if len(pts) > 1:
                c.line([p.at(*pts[0]), p.at(*pts[-1])], RED, 2)
        c.dot(*p.at(*place(q)), 5, RED)
c.text(795, 92, "Speed, as a share\nof light's", 16, bold=True)
for i, (a_, b_, col) in enumerate((("74.5%", "nearly every event", BLUE), ("99.4%", "1 event in 144", RED), ("99.999994%", "1 in 15 million", (122, 82, 168)), ("and so on", "ever nearer, ever rarer", GREY))):
    c.dot(805, 168 + 62 * i, 6, col)
    c.text(822, 157 + 62 * i, a_, 16, INK, bold=True)
    c.text(822, 179 + 62 * i, b_, 14, GREY)
c.text(795, 430, "All of them together put\nunder 3 strands across a\nunit of space.\n\nBut they share one rest\nframe: this one.", 15)
save_small(c, "figures/sf2_nested_circuits.png")

# ---- sf3: a history with a beginning
c = Canvas(1060, 640)
c.text(30, 18, "Start the log somewhere, and every place gets a rest frame of its own", 21, bold=True)
c.text(30, 48, "The golden grid after one beginning. Each wedge between two whole-number units has its own pair of strand directions.", 14, GREY)
p = Panel(c, (30, 80, 770, 610), (-13, 13), (-0.6, 18.02))
cols = {0: BLUE, 1: GREEN, 2: (122, 82, 168), -1: GREEN, -2: (122, 82, 168), -3: RED, 3: RED}
evs = [(a, b) for a in range(0, 60) for b in range(-40, 60) if a * a + a * b - b * b > 0 and 2 * a + b > 0 and p.inside(*place((a, b)))]
for q in evs:
    n, i, j = st.sector(q)
    for d in (0, 1) if j else (-1, 0, 1):
        r = place(st.add(q, st.unit(n + d)))
        if p.inside(*r):
            c.line([p.at(*place(q)), p.at(*r)], tuple((x + 2 * 255) // 3 for x in cols.get(n, RED)), 1.5)
for q in evs:
    c.dot(*p.at(*place(q)), 3.2, cols.get(st.sector(q)[0], RED))
c.line([p.at(-13, 13), p.at(0, 0), p.at(13, 13)], ORANGE, 2.5)
for n in range(-2, 2):
    X, T = place(st.add(st.unit(n), st.unit(n + 1)))
    r = (T * T + X * X) ** .5
    s = (12 if n in (-1, 0) else 10.4) / T
    arrow(c, p, X * s, T * s, X * s + 3 * X / r, T * s + 3 * T / r, INK, 4)
c.text(795, 92, "What comes for free", 16, bold=True)
c.text(795, 120, "Speed favours nobody in\nthe golden family: a boost\nturns the picture into\nitself, wedge by wedge.\n\nIt expands: new strands\nstart on the edges.", 15)
c.text(795, 290, "What is still missing", 16, RED, bold=True)
c.text(795, 318, "Signals stay in their\nown wedge. Light (orange)\ncrosses all of them.", 15)
c.text(795, 420, "Black arrows: each\nwedge's own rest frame,\npointing away from\nthe beginning.", 15, GREY)
save_small(c, "figures/sf3_a_beginning.png")
