"""Round 69: one frozen rule scored. Left: each family's phase from its measured masses against the rule's two ninths
of a radian: the charged leptons on it, the down-type and up-type quarks far below. Right: the neutrinos' ratio of
mass-squared splittings, the rule's 0.0035 against the measured range near 0.03, on a log scale."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig, (a1, a2) = plt.subplots(1, 2, figsize=(12, 4.8))
fams = [("charged leptons", 0.22222, "#2a7a2a"), ("down-type quarks", 0.1001, "#b04040"), ("up-type quarks", 0.0518, "#b04040")]
for i, (n, v, c) in enumerate(fams):
    a1.barh(2 - i, v, color=c, height=0.5); a1.text(v + 0.004, 2 - i, "%.3f rad" % v, va="center", fontsize=9)
a1.axvline(2 / 9, color="#555", ls="--"); a1.text(2 / 9 + 0.003, 2.45, "rule: two ninths", fontsize=9)
a1.set_yticks([2, 1, 0]); a1.set_yticklabels([f[0] for f in fams]); a1.set_xlim(0, 0.27); a1.set_ylim(-0.5, 2.7)
a1.set_xlabel("phase from the measured masses (radians)")
a1.set_title("the rule's phase: leptons hit (built to), quarks miss", fontsize=11)
a2.set_xscale("log")
a2.axvspan(0.02655, 0.03268, color="#2a7a2a", alpha=0.3, label="measured, NuFIT 6.0, three standard deviations")
a2.axvline(0.02956, color="#2a7a2a")
a2.plot([0.003535], [0.5], "o", ms=12, color="#b04040", label="the frozen rule: 0.0035")
a2.set_xlim(0.001, 0.1); a2.set_ylim(0, 1); a2.set_yticks([])
a2.set_xlabel("solar splitting over atmospheric splitting")
a2.legend(fontsize=9, loc="upper left")
a2.set_title("neutrinos: the rule's ratio is 8.4 times too small", fontsize=11)
for ax in (a1, a2):
    for sp in ("top", "right"):
        ax.spines[sp].set_visible(False)
fig.tight_layout()
save_small(fig, here / "figures" / "frozen_rule.png")
