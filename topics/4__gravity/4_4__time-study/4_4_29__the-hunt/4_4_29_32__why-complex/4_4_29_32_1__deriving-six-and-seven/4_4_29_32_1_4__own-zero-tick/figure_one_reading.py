"""Round 64: one reading for both numbers? Left: the tick, one arm walked in more and more meetings, read off the lift
(climbs to one radian) and off the element's part across (levels off at 1 - cos 1, well short); the dashed lines are
one radian and two ninths. Right: the meeting of one third and two thirds, once, read both ways: the lift misses two
ninths, the element hits it. Each reading hits one target and misses the other."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import cmath, math

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

ns = list(range(1, 41))
lift = [cmath.phase((1 + 1j / n) ** n) for n in ns]
elem = [(((1 + 1j / n) ** n - 1) / 1j).imag for n in ns]
fig, (a1, a2) = plt.subplots(1, 2, figsize=(12, 4.8), gridspec_kw={"width_ratios": [1.5, 1]})
a1.plot(ns, lift, "o-", color="#2a5aa0", ms=3, label="A1, read off the lift")
a1.plot(ns, elem, "s-", color="#d07a10", ms=3, label="A2, read off the element's part across")
a1.axhline(1, color="#555", ls="--"); a1.text(41, 1.0, "one radian", va="center", fontsize=9)
a1.axhline(2 / 9, color="#555", ls=":"); a1.text(41, 2 / 9, "two ninths", va="center", fontsize=9)
a1.set_xlabel("meetings the one arm is walked in"); a1.set_ylabel("angle (radians)")
a1.set_xlim(0, 48); a1.set_ylim(-0.05, 1.1); a1.legend(loc="center right", bbox_to_anchor=(0.98, 0.68), fontsize=9)
a1.set_title("the tick: only the lift reaches one radian", fontsize=11)
once = (1 + 1j / 3) * (1 + 2j / 3)
vals = [("A1 lift", cmath.phase(once), "#2a5aa0"), ("A2 element", ((once - 1) / 1j).imag, "#d07a10")]
for i, (n, v, c) in enumerate(vals):
    a2.bar(i, v, color=c, width=0.55); a2.text(i, v + 0.03, "%.3f rad" % v, ha="center", fontsize=9)
a2.axhline(2 / 9, color="#555", ls=":"); a2.text(0.5, 2 / 9 + 0.02, "two ninths", fontsize=9, ha="center")
a2.axhline(1, color="#555", ls="--"); a2.text(1.35, 1.02, "one radian", fontsize=9, ha="right")
a2.set_xticks([0, 1]); a2.set_xticklabels([v[0] for v in vals]); a2.set_ylim(0, 1.15)
a2.set_title("one third meets two thirds once:\nonly the element gives two ninths", fontsize=11)
for ax in (a1, a2):
    for sp in ("top", "right"):
        ax.spines[sp].set_visible(False)
fig.suptitle("each reading hits one number and misses the other", fontsize=12)
fig.tight_layout()
save_small(fig, here / "figures" / "one_reading.png")
