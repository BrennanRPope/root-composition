"""Figures for page 6.3.1, the Yang-Mills and confinement frontier review (Dec 20, 2026).
Each figure is saved as a 256-colour palette PNG at the moment it is made, by the shared saver."""
import math, pathlib, sys
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle, Circle

OUT = pathlib.Path(__file__).resolve().parent / "figures"

# ---- 1. status grid ----
C = {"proved": "#3a9d5d", "absent": "#7d8fa6", "partial": "#e0a030",
     "evidence": "#7fb8e6", "open": "#d9534f"}
L = {"proved": "proved", "absent": "proved absent", "partial": "partly proved / claimed, under review",
     "evidence": "open; simulations show it"}
rows = [
 ("Continuum, 2 dimensions",               ["proved", "proved", "proved"]),
 ("Continuum, 3 dimensions",               ["partial", "evidence", "evidence"]),
 ("Continuum, 4 dimensions (the Clay case)", ["partial", "evidence", "evidence"]),
 ("Lattice, strong coupling, any dimension", ["proved", "proved", "proved"]),
 ("Lattice SU(3), weak coupling, 4 dims",   ["proved", "evidence", "evidence"]),
 ("Lattice U(1), weak coupling, 4 dims",    ["proved", "absent", "absent"]),
 ("Lattice U(1), 3 dims",                   ["proved", "proved", "proved"]),
]
cols = ["exists", "mass gap", "area law"]
fig, ax = plt.subplots(figsize=(9.5, 4.8))
for i, (name, cells) in enumerate(rows):
    y = len(rows) - 1 - i
    ax.text(-0.1, y + 0.5, name, ha="right", va="center", fontsize=10)
    for j, c in enumerate(cells):
        ax.add_patch(Rectangle((j, y), 0.95, 0.9, color=C[c]))
for j, c in enumerate(cols):
    ax.text(j + 0.47, len(rows) + 0.25, c, ha="center", va="bottom", fontsize=10, weight="bold")
for k, (key, lab) in enumerate(L.items()):
    ax.add_patch(Rectangle((3.25, len(rows) - 1 - k * 0.9), 0.3, 0.6, color=C[key]))
    ax.text(3.65, len(rows) - 0.7 - k * 0.9, lab, va="center", fontsize=9)
ax.set_xlim(-4.3, 6.8); ax.set_ylim(-0.2, len(rows) + 1.1); ax.axis("off")
ax.set_title("Yang-Mills theory: what is proved where (Dec 2026)", fontsize=12)
save_small(fig, OUT / "status_grid.png", dpi=110, bbox_inches="tight"); plt.close(fig)

# ---- 2. static potential ----
r = [0.05 + 0.01 * i for i in range(200)]
sig, kap = 0.98, 0.10   # GeV/fm string tension (sqrt sigma ~ 440 MeV); Coulomb term in GeV fm
V = [-kap / x + sig * x for x in r]
rb = 1.2
Vb = [v if x < rb else -kap / rb + sig * rb for x, v in zip(r, V)]
fig, ax = plt.subplots(figsize=(7, 4.2))
ax.plot(r, V, color="#c0392b", lw=2.4, label="no light quarks: the rope keeps stretching (area law)")
ax.plot(r, Vb, color="#2471a3", lw=2.0, ls="--", label="with light quarks: the rope snaps into two mesons")
ax.axvline(rb, color="#888", lw=0.8, ls=":")
ax.text(rb + 0.03, 0.55, "breaking distance,\naround a femtometre", fontsize=9, color="#555")
ax.text(0.15, 1.15, "slope = string tension,\nabout (440 MeV) squared,\nroughly 1 GeV per fm", fontsize=9)
ax.set_xlabel("distance between quark and antiquark (fm)"); ax.set_ylabel("energy (GeV)")
ax.set_ylim(-1.2, 2.0); ax.legend(fontsize=8.5, loc="lower right")
ax.set_title("Lattice picture of confinement (schematic shape, typical numbers)", fontsize=11)
save_small(fig, OUT / "static_potential.png", dpi=110, bbox_inches="tight"); plt.close(fig)

# ---- 3. charge clock = colour clock ----
fig, ax = plt.subplots(figsize=(6.2, 6.2))
ax.add_patch(Circle((0, 0), 1, fill=False, lw=1.5, color="#555"))
hours = {0: ("whole charges\n0, -1 (and +1)\nleptons, hadrons\nseen alone", "#3a9d5d"),
         1: ("charge +1/3 or -2/3\n(antidown-type,\nup-type antiquark)", "#d9534f"),
         2: ("charge -1/3 or +2/3\n(down-type, up-type\nquarks)", "#d9534f")}
for t, (lab, col) in hours.items():
    a = math.pi / 2 - 2 * math.pi * t / 3
    ax.plot([0, math.cos(a)], [0, math.sin(a)], color=col, lw=1)
    ax.add_patch(Circle((math.cos(a), math.sin(a)), 0.09, color=col))
    ax.text(1.42 * math.cos(a), 1.42 * math.sin(a), lab, ha="center", va="center", fontsize=9)
# round 63's eight fillings, by count of filled slots
for n, cnt in [(0, 1), (1, 3), (2, 3), (3, 1)]:
    q = -n / 3
    t = (round(-3 * q)) % 3 if n in (0, 3) else (2 if n == 1 else 1)
    a = math.pi / 2 - 2 * math.pi * t / 3
    for k in range(cnt):
        rr = 0.55 + 0.09 * k + (0.04 if n == 3 else 0)
        ax.add_patch(Circle((rr * math.cos(a) + (0.05 if n == 3 else 0), rr * math.sin(a)), 0.035, color="#222"))
ax.text(0, -2.05, "Turning by one colour step (the centre of SU(3)) turns each state by its hour.\n"
        "Charge mod one sets the hour: this is the known Z6 link between charge and colour.\n"
        "Black dots: the eight slot fillings of round 63 of page 4.4.29.32.1.4 (charges 0, -1/3, -2/3, -1).",
        ha="center", fontsize=8.5)
ax.set_xlim(-2.1, 2.1); ax.set_ylim(-2.3, 2.1); ax.axis("off"); ax.set_aspect("equal")
ax.set_title("The colour clock is the charge clock", fontsize=12)
save_small(fig, OUT / "charge_clock.png", dpi=110, bbox_inches="tight"); plt.close(fig)

# ---- 4. where quark Koide sits depends on what 'mass' means ----
fig, ax = plt.subplots(figsize=(8.2, 3.6))
ax.axvline(2 / 3, color="#3a9d5d", lw=2); ax.text(2 / 3, 5.35, "cone, two thirds\n(charged leptons)", ha="center", fontsize=9, color="#3a9d5d")
ax.axvline(1.1418, color="#2471a3", lw=2, ls="--"); ax.text(1.1418, 5.35, "fully compounded\nreading, 1.1418", ha="center", fontsize=9, color="#2471a3")
items = [
 (4.4, "down-type, mixed mass definitions", 0.60, 0.80, None),
 (3.7, "up-type, mixed mass definitions", 0.73, 0.93, None),
 (2.9, "down-type, MS-bar at one scale (page 4.4.29.32.1.4)", 0.7461, 0.7495, 0.7478),
 (2.2, "up-type, MS-bar at one scale (page 4.4.29.32.1.4)", 0.8866, 0.8887, 0.8876),
 (1.4, "all six quarks together, MS-bar", 0.691, 0.705, None),
 (0.6, "top, bottom, charm across families", 0.6627, 0.6627, 0.6627),
]
for y, lab, lo, hi, mid in items:
    ax.plot([lo, hi], [y, y], color="#c0392b", lw=6, solid_capstyle="butt")
    if mid: ax.plot([mid], [y], "s", color="#7b241c", ms=5)
    ax.text(0.585, y, lab, ha="right", va="center", fontsize=8.5)
ax.set_xlim(0.2, 1.2); ax.set_ylim(0, 6.2); ax.set_yticks([])
ax.set_xlabel("Koide's quotient Q")
ax.set_title("A confined quark has no single mass, so its Q moves with the definition", fontsize=11)
save_small(fig, OUT / "koide_quark_readings.png", dpi=110, bbox_inches="tight"); plt.close(fig)
print("ok")
