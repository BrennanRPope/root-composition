"""Round 65: triality from the clock and the shift. Left: the eight fillings of three colour slots, coloured by how
far the centre (clock-then-shift against shift-then-clock) turns them: none for the empty and full fillings (whole
charge), a third for one filled slot, two thirds for two. Right: every input to the result, marked derived, reading,
assumed, chosen or measured."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import math, itertools

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig, (a1, a2) = plt.subplots(1, 2, figsize=(13, 5), gridspec_kw={"width_ratios": [1.2, 1]})
cols = {0: "#2a7a2a", 1: "#d07a10", 2: "#b04040"}
corners = [(math.cos(math.pi / 2 + 2 * math.pi * s / 3), math.sin(math.pi / 2 + 2 * math.pi * s / 3)) for s in range(3)]
groups = {j: [f for f in itertools.product([0, 1], repeat=3) if sum(f) == j] for j in range(4)}
for j, fs in groups.items():
    for r, f in enumerate(fs):
        cx, cy = 3 * j, -2.6 * r
        k = j % 3
        a1.add_patch(plt.Polygon([(cx + 0.8 * x, cy + 0.8 * y) for x, y in corners], fill=False, color=cols[k], lw=2))
        for s in range(3):
            x, y = cx + 0.8 * corners[s][0], cy + 0.8 * corners[s][1]
            a1.plot(x, y, "o", ms=9, color=cols[k] if f[s] else "white", mec=cols[k])
    a1.text(3 * j, 1.4, "%d filled\ncharge %s\ncentre turns %s" % (j, ["0", "−1/3", "−2/3", "−1"][j],
            ["none", "a third", "two thirds", "none"][j]), ha="center", fontsize=9)
a1.set_xlim(-1.3, 10.3); a1.set_ylim(-6.3, 2.6); a1.set_aspect("equal"); a1.axis("off")
a1.set_title("the centre turns a filling by its count of filled slots", fontsize=11)

rows = [("three slots", "chosen (round 44's ladder)", "#b04040"),
        ("clock, shift, ZX = ωXZ", "derived from that ladder", "#2a7a2a"),
        ("centre turns j thirds", "derived", "#2a7a2a"),
        ("a filling's turns multiply", "reading", "#d07a10"),
        ("slots as colour", "reading (round 45 read them as generations)", "#d07a10"),
        ("charge adds over slots", "assumed (round 57)", "#b04040"),
        ("a third per slot", "derived from the shift", "#2a7a2a"),
        ("full filling is −1", "measured unit", "#555555"),
        ("round 63's shift rule", "not triality: misses on colour sums", "#b04040")]
for i, (a, b, c) in enumerate(rows):
    y = len(rows) - i
    a2.text(0.0, y, a, fontsize=10, va="center")
    a2.text(0.48, y, b, fontsize=10, va="center", color=c)
a2.set_xlim(0, 1.2); a2.set_ylim(0.3, len(rows) + 0.8); a2.axis("off")
a2.set_title("every input, and where it comes from", fontsize=11)
fig.suptitle("the centre and its lock with charge follow from the clock and shift; the slots and the adding are put in", fontsize=12)
fig.tight_layout()
save_small(fig, here / "figures" / "colour_centre.png")
