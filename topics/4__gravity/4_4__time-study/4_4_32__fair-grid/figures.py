"""Pictures for page 4.4.32, drawn with Pillow and numpy only. Run checks.py first (it writes results.json)."""
import json
import pathlib
import sys
import numpy as np
from PIL import Image, ImageDraw, ImageFont
import fairgrid as fg

sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small

R = json.load(open("results.json"))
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


# ---------------------------------------------------------------- fg1: two grids, three observers
c = Canvas(1080, 830)
c.text(30, 18, "Two whole-number grids, seen by three observers", 22, bold=True)
c.text(30, 50, "Same number of events per area. The orange region is the same size in every picture.", 15, GREY)
a = np.arange(-160, 161)
A, B = np.meshgrid(a, a)
A, B = A.ravel(), B.ravel()
sq = (A + B) / 2 ** 0.5, (A - B) / 2 ** 0.5
go = (A + B * fg.PHI) / fg.S5 ** 0.5, (A + B * fg.PSI) / fg.S5 ** 0.5
for row, (name, (u, v), col) in enumerate((("Square grid", sq, RED), ("Golden grid", go, BLUE))):
    c.text(30, 100 + 355 * row, name, 17, col, bold=True)
    for k, (eta, lab) in enumerate(((0.0, "at rest"), (1.3, "moving at 86% of light speed"), (2.6, "moving at 99% of light speed"))):
        x0 = 30 + 350 * k
        p = Panel(c, (x0, 128 + 355 * row, x0 + 320, 418 + 355 * row), (-7, 7), (-6.35, 6.35))
        uu, vv = u * np.exp(eta), v * np.exp(-eta)
        T, X = (uu + vv) / 2 ** 0.5, (uu - vv) / 2 ** 0.5
        h = 4.6
        c.poly([p.at(0, h), p.at(h, 0), p.at(0, -h), p.at(-h, 0)], fill=(253, 235, 214), outline=ORANGE, w=2)
        s = (np.abs(T) < 6.3) & (np.abs(X) < 6.95)
        p.dots(X[s], T[s], 3.4, col)
        n = int((np.abs(T) + np.abs(X) < h).sum())
        c.text(x0 + 160, 424 + 355 * row, f"{lab}: {n} events inside", 14, INK, "ma")
save_small(c, "figures/fg1_two_grids.png")

# ---------------------------------------------------------------- fg2: the count, frame by frame
c = Canvas(1000, 520)
c.text(30, 18, "How far the count misses the size, for regions of 1000 events", 21, bold=True)
et = [i / 2 for i in range(11)]
g = [R["count"][f"1000,{e:.1f}"][0] for e in et]
s = [R["count"][f"1000,{e:.1f}"][1] for e in et]
p = Panel(c, (90, 90, 720, 440), (0, 5), (-0.5, 3.6))
p.ticks([(i, str(i)) for i in range(6)], [(i, f"{10**i:,}") for i in range(4)], "how fast the observer moves (rapidity; 5 is 99.99% of light speed)", "typical miss, in events")
p.line([0, 5], [np.log10(1000 ** .5)] * 2, GREY, 3)
p.line(et, np.log10(s), RED, 3)
p.line(et, np.log10(g), BLUE, 3)
p.dots(et, np.log10(s), 5, RED)
p.dots(et, np.log10(g), 5, BLUE)
c.text(740, p.at(0, np.log10(s[-1]))[1], "square grid: the\nfaster you go, the\nworse it counts", 15, RED, "lm")
c.text(740, p.at(0, 1.5)[1], "random events:\n32, whoever counts", 15, GREY, "lm")
c.text(740, p.at(0, np.log10(g[-1]))[1], "golden grid: about\n1, whoever counts", 15, BLUE, "lm")
save_small(c, "figures/fg2_fair_count.png")

# ---------------------------------------------------------------- fg3: more directions
c = Canvas(1040, 560)
c.text(30, 18, "More space directions: can any observer squash the grid?", 21, bold=True)
c.text(30, 48, "The longest step you need to reach every event. Growing means empty gaps open up for fast observers.", 15, GREY)
p = Panel(c, (90, 120, 610, 480), (0, 8), (-0.2, 3.6))
p.ticks([(i, str(i)) for i in range(0, 9, 2)], [(i, f"{10**i:,}") for i in range(4)], "how fast the observer moves (rapidity)", "longest step (one event per unit volume)")
for key, col, w in (("3,1", RED, 3), ("4,1", RED, 3), ("3,3", GREEN, 3), ("4,7", BLUE, 3)):
    y = [np.log10(R["steps"][f"{key},{e}"]) for e in range(9)]
    p.line(range(9), y, col, w)
    p.dots(range(9), y, 4, col)
c.text(300, 175, "cubic grid,\n2 or 3 directions", 15, RED)
c.text(330, 385, "3t² − x² − y²  and  7t² − x² − y² − z²", 15, BLUE)
c.text(650, 120, "Plain grids fair to every observer", 16, bold=True)
for i, (a_, b_, col) in enumerate((("1 space direction", "yes: the golden grid is the fairest", BLUE), ("2 space directions", "yes: 3t² − x² − y²", BLUE),
                                 ("3 space directions", "yes: 7t² − x² − y² − z²", BLUE), ("4 or more", "never: some step always\nlies along a light ray", RED))):
    c.dot(660, 172 + 72 * i, 7, col)
    c.text(680, 160 + 72 * i, a_, 16, INK, bold=True)
    c.text(680, 183 + 72 * i, b_, 15, col)
c.text(650, 455, "This limits plain grids. It does not explain\nwhy space has three directions.", 14, GREY)
save_small(c, "figures/fg3_more_directions.png")

# ---------------------------------------------------------------- fg4: why the exact light waves are lost
c = Canvas(1040, 560)
c.text(30, 18, "Why a fair grid can't carry the log's exact light waves", 21, bold=True)
for k, (name, (u, v), col) in enumerate((("Square grid: a light ray runs from event to event", sq, RED), ("Golden grid: a light ray never meets a second event", go, BLUE))):
    x0 = 30 + 500 * k
    c.text(x0, 62, name, 15, col, bold=True)
    p = Panel(c, (x0, 92, x0 + 480, 500), (-5.2, 5.2), (-1, 7.84))
    T, X = (u + v) / 2 ** 0.5, (u - v) / 2 ** 0.5
    s_ = (np.abs(X) < 5.1) & (T > -.9) & (T < 7.7)
    p.line([0, 5.1], [0, 5.1], ORANGE, 3)
    p.line([0, -5.1], [0, 5.1], ORANGE, 3)
    if k:
        n_ = fg.S5 ** 0.5
        for (aa, bb), lab, dx in (((1, 0), "", 0), ((1, 1), "fastest short step:\n75% of light speed", 0)):
            uu, vv = (aa + bb * fg.PHI) / n_, (aa + bb * fg.PSI) / n_
            t1, x1 = (uu + vv) / 2 ** 0.5, (uu - vv) / 2 ** 0.5
            m_ = min(7.3 / t1, 5.1 / x1 if x1 > 1e-9 else 99)
            p.line([0, x1 * m_], [0, t1 * m_], (150, 180, 215), 2.5)
            p.dots([x1 * j for j in range(1, 9)], [t1 * j for j in range(1, 9)], 7, (150, 180, 215))
    p.dots(X[s_], T[s_], 4, col)
    if not k:
        p.dots([j / 2 ** .5 * 2 ** .5 for j in range(1, 6)], range(1, 6), 6, ORANGE)
        p.dots([-j for j in range(1, 6)], range(1, 6), 6, ORANGE)
c.text(30, 514, "Orange: light rays from one event. The log hands a light wave on along them, so it needs events there.", 15)
c.text(30, 536, "Pale blue: the steps the log can use instead. Its waves run on them exactly, but slower than light.", 15, GREY)
save_small(c, "figures/fg4_no_light_step.png")

# ---------------------------------------------------------------- fg5: a curved spacetime made of whole numbers
N = 200009
for N in range(200009, 200400):
    if N % 3 and N % 4 == 1 and len(fg.whole_events(N, 40)) > 260:
        break
P = fg.whole_events(N, int(N ** .5 * np.sinh(1.7) / 3 ** .5))
eta, th = fg.light_coords(P, N)
c = Canvas(1040, 640)
c.text(30, 18, "A curved spacetime made of whole numbers", 21, bold=True)
c.text(30, 48, f"Every dot is a whole-number answer of x² + y² − 3z² = {N}. Light runs at 45° in this map; time runs up.", 15, GREY)
p = Panel(c, (30, 84, 690, 590), (-1.7, 1.7), (-1.303, 1.303))
O, a1, b1, a0, b0 = (0.05, -0.05), 1.15, .95, .95, 1.05       # O and the reach of each light ray from it
uO, vO = O[1] + O[0], O[1] - O[0]
def rect(u0, u1, v0, v1):
    return [p.at((u - v) / 2, (u + v) / 2) for u, v in ((u0, v0), (u1, v0), (u1, v1), (u0, v1))]
pieces = {"future": (uO, uO + a1, vO, vO + b1), "past": (uO - a0, uO, vO - b0, vO), "right": (uO, uO + a1, vO - b0, vO), "left": (uO - a0, uO, vO, vO + b1)}
cols = {"future": ((252, 224, 196), ORANGE), "past": ((252, 224, 196), ORANGE), "left": ((212, 226, 243), BLUE), "right": ((212, 226, 243), BLUE)}
uu, vv = eta + th, eta - th
cnt = {}
for k, r in pieces.items():
    c.poly(rect(*r), fill=cols[k][0], outline=(255, 255, 255), w=2)
    cnt[k] = int(((uu > r[0]) & (uu < r[1]) & (vv > r[2]) & (vv < r[3])).sum())
p.dots(th, eta, 2.1, (70, 76, 88))
for k, r in pieces.items():
    x, y = p.at(((r[0] + r[1]) / 2 - (r[2] + r[3]) / 2) / 2, ((r[0] + r[1]) / 2 + (r[2] + r[3]) / 2) / 2)
    c.d.rounded_rectangle([(x - 48) * S, (y - 13) * S, (x + 48) * S, (y + 13) * S], 6 * S, fill="white")
    c.text(x, y, f"{k} {cnt[k]}", 15, cols[k][1], "mm", True)
FP, RL = cnt["future"] * cnt["past"], cnt["left"] * cnt["right"]
c.text(715, 92, "Cut a region with two light\nrays and count the pieces.", 16, bold=True)
c.text(715, 156, "Flat spacetime:\nfuture × past = left × right", 16)
c.text(715, 226, f"Here:\nfuture × past = {FP:,}\nleft × right = {RL:,}", 16, ORANGE)
c.text(715, 320, "The mismatch is the curvature.\nNo ruler and no clock is used,\nonly which came first and\nhow many.", 16)
k_ = fg.curvature_from_four(cnt["future"], cnt["past"], cnt["right"], cnt["left"])
dens = len(P) / (4 * np.pi * np.sinh(1.7))
c.text(715, 440, f"With {sum(cnt.values())} events this is rough:\nright sign, {k_*dens:.1f} times the size.\nEighty regions of a finer one\ngave {np.mean(R['est']):.3f} ± {np.std(R['est'])/80**.5:.3f} times it.", 16, GREEN)
print("fg5", N, len(P), cnt, k_ * dens)
save_small(c, "figures/fg5_whole_number_curvature.png")

# ---------------------------------------------------------------- fg6: a curvature map from order and counts
c = Canvas(1080, 470)
c.text(30, 18, "Curvature that changes from place to place, read off by order and counting", 20, bold=True)
U, W, _ = fg.bump_events(5200)
p = Panel(c, (30, 90, 340, 400), (-1, 1), (-1, 1))
c.text(30, 60, "The events (a crowd in the middle)", 15)
p.dots(U, W, 1.5, (70, 76, 88))
E, T = np.array(R["bump_est"]).reshape(17, 17), np.array(R["bump_true"]).reshape(17, 17)
def colour(z):
    z = max(-1, min(1, z / .9))
    e = ORANGE if z > 0 else BLUE
    return tuple(int(255 + (q - 255) * abs(z)) for q in e)
for k, (M, lab) in enumerate(((E, "Curvature found by counting"), (T, "The known curvature"))):
    x0 = 385 + 345 * k
    c.text(x0, 60, lab, 15)
    w_ = 310 / 17
    for i in range(17):
        for j in range(17):
            x, y = x0 + i * w_, 400 - (j + 1) * w_
            c.d.rectangle([x * S, y * S, (x + w_) * S, (y + w_) * S], fill=colour(M[i, j]))
    c.poly([(x0, 90), (x0 + 310, 90), (x0 + 310, 400), (x0, 400)], outline=PALE, w=1.5)
c.text(30, 415, "Axes are the two light directions. Orange curves one way, blue the other, white is flat.", 15, GREY)
c.text(30, 438, f"At 289 places the two maps agree with correlation {np.corrcoef(E.ravel(), T.ravel())[0,1]:.3f}.", 15, GREY)
save_small(c, "figures/fg6_curvature_map.png")
