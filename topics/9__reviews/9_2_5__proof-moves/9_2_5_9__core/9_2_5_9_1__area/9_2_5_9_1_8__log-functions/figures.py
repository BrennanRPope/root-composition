"""Page 9.2.5.9.1.8: a log and its compaction, as a tape and as a walk.
Run: python3 figures.py (writes figures/compaction.png, 256 colours). Needs Pillow only. The log is compacted and its totals worked out
here first, by the code of checks.py, and nothing is drawn that was not worked out."""
import contextlib, io, os
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from PIL import Image, ImageDraw, ImageFont
from figure_save import save_small
with contextlib.redirect_stdout(io.StringIO()):
    from checks import compact, layer_aggregates

here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
S = 2                                                       # drawn twice as large, then halved, so edges are smooth
INK, GREY, PALE, BLUE, AMBER, RED = "#1f2933", "#5b6770", "#d5dade", "#2b6cb0", "#b7791f", "#b83232"

log = [((2, 0), 1), ((1, 0), 1), ((1, 0), -1), ((0, 0), 1), ((0, 2), 1), ((-1, 0), 1), ((0, 1), 1), ((0, 1), -1), ((-1, 0), -1), ((3, 0), 1)]
short = compact(log)
totals = layer_aggregates(log, 1, 2, 5)[0]
assert short == [((2, 0), 1), ((0, 2), 1), ((3, 0), 1)] and totals == layer_aggregates(short, 1, 2, 5)[0]

W, H = 1400, 860
img = Image.new("RGB", (W * S, H * S), "white"); d = ImageDraw.Draw(img)


def font(size, bold=False):
    for name in (["DejaVuSans-Bold.ttf", "LiberationSans-Bold.ttf"] if bold else ["DejaVuSans.ttf", "LiberationSans-Regular.ttf"]):
        try: return ImageFont.truetype(name, size * S)
        except OSError: pass
    return ImageFont.load_default(size * S)


def text(x, y, s, size=20, col=INK, bold=False, anchor="mm"): d.text((x * S, y * S), s, font=font(size, bold), fill=col, anchor=anchor)


def line(p, q, col, w=4, dashed=False):
    (x0, y0), (x1, y1) = p, q; n = max(1, int((abs(x1 - x0) + abs(y1 - y0)) / 13)) if dashed else 1
    for i in range(n):
        a, b = i / n, (i + (0.55 if dashed else 1)) / n
        d.line([((x0 + a * (x1 - x0)) * S, (y0 + a * (y1 - y0)) * S), ((x0 + b * (x1 - x0)) * S, (y0 + b * (y1 - y0)) * S)], fill=col, width=w * S)


def arrow(p, q, col, w=5, dashed=False):
    (x0, y0), (x1, y1) = p, q; L = ((x1 - x0)**2 + (y1 - y0)**2)**.5; ux, uy = (x1 - x0) / L, (y1 - y0) / L; h = 15
    line(p, (x1 - ux * h * .8, y1 - uy * h * .8), col, w, dashed)
    d.polygon([(x1 * S, y1 * S), ((x1 - ux * h - uy * h * .55) * S, (y1 - uy * h + ux * h * .55) * S), ((x1 - ux * h + uy * h * .55) * S, (y1 - uy * h - ux * h * .55) * S)], fill=col)


def words(v, m):
    if v == (0, 0): return "nothing"
    way = {(True, False): "right", (False, False): "left"}[(v[0] > 0, v[1] > 0)] if v[1] == 0 else "up"
    return f"{way} {abs(v[0] + v[1])}"


kept = []; it = list(short)
for e in log:                                               # the kept entries, matched in order from the front
    kept.append(bool(it) and e == it[0]); it = it[1:] if kept[-1] else it
assert not it

# The two tapes
bw, x0 = 118, 110
text(x0, 34, "the log: ten entries, oldest first", 23, INK, True, "lm")
for i, ((v, m), k) in enumerate(zip(log, kept)):
    x, y = x0 + i * bw, 62; col = BLUE if k else (GREY if v == (0, 0) else AMBER)
    d.rounded_rectangle([x * S, y * S, (x + bw - 10) * S, (y + 74) * S], 10 * S, outline=col, width=3 * S, fill="#eef4fb" if k else "white")
    if m < 0: text(x + (bw - 10) / 2, y + 23, "undo", 18, RED, True); text(x + (bw - 10) / 2, y + 49, words(v, m), 19, col)
    else: text(x + (bw - 10) / 2, y + 37, words(v, m), 19, col, k)


def bracket(i, j, y, s):
    a, b = x0 + i * bw + 54, x0 + j * bw + 54
    line((a, 142), (a, y), AMBER, 3); line((b, 142), (b, y), AMBER, 3); line((a, y), (b, y), AMBER, 3); text((a + b) / 2, y + 15, s, 16, AMBER)


bracket(1, 2, 160, "cancel"); bracket(6, 7, 160, "cancel"); bracket(5, 8, 196, "then these two meet, and cancel")
text(x0 + 3 * bw + 54, 156, "goes nowhere", 16, GREY)
text(x0, 262, "compacted: three entries, in their old order", 23, INK, True, "lm")
for i, (v, m) in enumerate(short):
    x, y = x0 + i * bw, 288
    d.rounded_rectangle([x * S, y * S, (x + bw - 10) * S, (y + 58) * S], 10 * S, outline=BLUE, width=3 * S, fill="#eef4fb"); text(x + (bw - 10) / 2, y + 29, words(v, m), 19, BLUE, True)

# The two walks
u = 92
for ox, entries, title in [(130, log, "the walk, with its there-and-backs"), (800, short, "the walk that is left")]:
    oy = 760; text(ox + 2.5 * u, 402, title, 22, INK, True); x, y = 0, 0; drawn = {}
    for (v, m) in entries:
        if v == (0, 0): continue
        nx, ny = x + m * v[0], y + m * v[1]; main = (v, m) in short
        n = [ox + x * u, oy - y * u]; e = [ox + nx * u, oy - ny * u]
        if not main:                                        # out on one side of the line, back on the other
            s = 8 * (1 if m > 0 else -1); n, e = ([n[0] + s, n[1]], [e[0] + s, e[1]]) if v[0] == 0 else ([n[0], n[1] + s], [e[0], e[1] + s])
        arrow(n, e, BLUE if main else (AMBER if m > 0 else RED), 6 if main else 4, m < 0); x, y = nx, ny
    for q, s in (((0, 0), "start"), ((x, y), "end")):
        cx, cy = ox + q[0] * u, oy - q[1] * u; d.ellipse([(cx - 7) * S, (cy - 7) * S, (cx + 7) * S, (cy + 7) * S], fill=INK); text(cx, cy + 25, s, 18, GREY)
R, U = 0, 1
note = f"both, on dial 1:   right {totals[(R,)]}   ·   up {totals[(U,)]}   ·   right then up {totals[(R, U)]}   ·   up then right {totals[(U, R)]}   ·   right, up, right {totals[(R, U, R)]}   ·   and every other total"
text(W / 2, 832, note, 20, "#1f8a5b", True)
save_small(img.resize((W, H), Image.LANCZOS), os.path.join(here, "figures", "compaction.png"))
