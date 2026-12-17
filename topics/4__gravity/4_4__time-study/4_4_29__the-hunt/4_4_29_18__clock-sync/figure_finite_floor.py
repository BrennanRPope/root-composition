"""Why one sign: what finitely many states give. Three panels:
1. a finite world where a pair can always be added: the energy can only take finitely many values, so pairs are free;
2. a world with room for N pairs: a cheapest state exists for either sign (the empty one or the packed one);
3. growing the room: the cheapest energy keeps one floor for every size only when a pair costs at least zero."""
import io
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from PIL import Image


def save_small(fig, path, **kw):
    """Save a figure as a 256-colour palette PNG (the repo's figure rule)."""
    buf = io.BytesIO()
    fig.savefig(buf, format="png", **kw)
    Image.open(buf).convert("RGB").quantize(256).save(path, optimize=True)


fig, ax = plt.subplots(1, 3, figsize=(13, 4.2))
# 1
B = 3
xs = list(range(0, 9))
ax[0].axhspan(-B, B, color="#cfe0f5")
ax[0].plot(xs, [x * 1 for x in xs], "o-", color="#c0392b", label="pair costs 1: leaves the band")
ax[0].plot(xs, [0 for _ in xs], "o-", color="#2c7a3f", label="pair costs 0: stays")
ax[0].set_title("1. finitely many states, pairs never run out\nenergies stay in a band, so pairs are free", fontsize=10)
ax[0].set_xlabel("pairs added")
ax[0].set_ylabel("energy")
ax[0].legend(fontsize=8, loc="upper left")
# 2
N = 6
js = list(range(N + 1))
ax[1].plot(js, [j * 1 for j in js], "o-", color="#2c7a3f", label="pair costs +1: empty is cheapest")
ax[1].plot(js, [j * -1 for j in js], "o-", color="#c0392b", label="pair costs −1: packed is cheapest")
ax[1].plot([0], [0], "*", ms=16, color="#2c7a3f")
ax[1].plot([N], [-N], "*", ms=16, color="#c0392b")
ax[1].axvline(N, ls=":", color="k")
ax[1].text(N - 0.1, 4.5, "room runs out", ha="right", fontsize=8)
ax[1].set_title("2. room for N pairs\na cheapest state exists for either sign", fontsize=10)
ax[1].set_xlabel("pairs made")
ax[1].legend(fontsize=8, loc="lower left")
# 3
Ns = list(range(0, 13))
ax[2].plot(Ns, [0 for _ in Ns], "o-", color="#2c7a3f", label="pair costs ≥ 0: floor at 0")
ax[2].plot(Ns, [-n for n in Ns], "o-", color="#c0392b", label="pair costs −1: no floor")
ax[2].axhline(-5, ls="--", color="k")
ax[2].text(12, -4.6, "any floor you pick", ha="right", fontsize=8)
ax[2].set_title("3. grow the room\none floor for every size only if a pair costs ≥ 0", fontsize=10)
ax[2].set_xlabel("room N")
ax[2].set_ylabel("cheapest energy")
ax[2].legend(fontsize=8, loc="lower left")
fig.tight_layout()
save_small(fig, "figures/cs_finite_floor.png", dpi=100)
