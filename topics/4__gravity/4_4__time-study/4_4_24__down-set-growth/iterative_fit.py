"""An iterative search (about 20 s): score many seed settings, keep the closest few, search near them, repeat.

A setting is either a number seed (state size w, seed value) or a switch setting (s switches spelling a word of law
pieces, which pieces, state size).  Each setting writes 300 causal sets by transitive percolation (n = 30, p = 1/4).
Its fit is chi2 = the sum over seven statistics (relations, links, interval abundances N1 to N3, longest chain,
Myrheim–Meyer dimension) of the squared z of its mean against the search reference's mean: lower is closer, and two
independent truly random-looking streams score about 7 on average.

Pass 1 scores a broad spread; each later pass scores the neighbours of the four best (state size up and down, the
next seeds, one switch flipped, one switch added), until no new neighbour is left to try (at most five passes).  Every setting kept is also scored against a fresh, held-out reference, which shows whether "closer" is real.
Writes iterative_fit.json and figures/ps5_iterative_fit.png.
"""
import json
import time
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import seedlib as S

t0 = time.time()
n, SETS = 30, 300
NEED = n * (n - 1) * SETS
GOOD = list(S.PIECES)
PIECESETS = {"good": GOOD, "with dial 0": [GOOD[0], (1, S.MMIX_A)]}
search_ref = S.grow(S.reference(b"search reference", NEED), n, SETS)
held_ref = S.grow(S.reference(b"held-out reference", NEED), n, SETS)


def fit(st, ref):
    se = np.sqrt(st.var(0, ddof=1) / len(st) + ref.var(0, ddof=1) / len(ref))
    return float((((st.mean(0) - ref.mean(0)) / np.where(se > 0, se, 1)) ** 2).sum())


def stream(c):
    if c[0] == "number":
        _, w, seed = c
        return S.law_lcg(w, seed, NEED)
    _, s, cfg, pieces, w = c
    S.PIECES = PIECESETS[pieces]
    b = S.law_switches(s, cfg, NEED, w=w)
    S.PIECES = GOOD
    return b


def name(c):
    if c[0] == "number":
        return f"number seed {c[2]} in {c[1]} bits"
    return f"{c[1]} switches = {c[2]:0{max(c[1], 1)}b}, {c[3]} pieces, {c[4]}-bit state"


cache = {}


def score(c):
    if c not in cache:
        st = S.grow(stream(c), n, SETS)
        cache[c] = (fit(st, search_ref), fit(st, held_ref))
    return cache[c]


def neighbours(c):
    out = []
    if c[0] == "number":
        _, w, seed = c
        for w2 in (w - 4, w - 2, w + 2, w + 4):
            if 8 <= w2 <= 64:
                out.append(("number", w2, seed))
        out += [("number", w, seed + 1), ("number", w, seed * 3 + 1)]
    else:
        _, s, cfg, pieces, w = c
        out += [("switches", s, cfg ^ (1 << i), pieces, w) for i in range(s)]
        if s < 8:
            out += [("switches", s + 1, cfg, pieces, w), ("switches", s + 1, cfg | (1 << s), pieces, w)]
        for w2 in (w - 8, w + 8):
            if 16 <= w2 <= 64:
                out.append(("switches", s, cfg, pieces, w2))
    return out


noise = [fit(S.grow(S.reference(f"noise {i}".encode(), NEED), n, SETS), search_ref) for i in range(8)]

first = [("number", w, sd) for w in (8, 12, 16, 20, 24, 32, 48, 64) for sd in (12345, 2718281, 3141592)]
first += [("switches", s, cfg, "good", 64) for s, cfg in ((1, 0), (1, 1), (2, 1), (2, 2), (3, 5), (3, 6))]
first += [("switches", 2, 1, "with dial 0", 64), ("switches", 2, 3, "good", 16), ("switches", 3, 6, "good", 24)]

passes, pool, best_prev = [], first, None
for p in range(1, 6):
    for c in pool:
        score(c)
    ranked = sorted(cache, key=lambda c: cache[c][0])
    keep = ranked[:4]
    worst = ranked[-3:]
    passes.append({"pass": p, "scored_so_far": len(cache),
                   "best": [[name(c), round(cache[c][0], 2), round(cache[c][1], 2)] for c in keep],
                   "worst": [[name(c), round(cache[c][0], 1)] for c in worst]})
    b = cache[keep[0]][0]
    print(f"pass {p}: {len(cache)} settings scored, best fit {b:.2f} (held-out {cache[keep[0]][1]:.2f}) "
          f"{name(keep[0])}; worst {cache[worst[-1]][0]:.0f}")
    best_prev = b if best_prev is None else min(best_prev, b)
    pool = [x for c in keep for x in neighbours(c) if x not in cache]
    if not pool:                                          # nothing new near the best: the search has settled
        break

kept = sorted(cache, key=lambda c: cache[c][0])[:10]
out = {"noise_floor": [round(x, 2) for x in noise], "passes": passes,
       "top10": [[name(c), round(cache[c][0], 2), round(cache[c][1], 2)] for c in kept],
       "all": [[name(c), round(v[0], 2), round(v[1], 2)] for c, v in sorted(cache.items(), key=lambda kv: kv[1][0])]}
json.dump(out, open("iterative_fit.json", "w"), indent=1)

fig, ax = plt.subplots(1, 2, figsize=(13, 4.8))
xs = [q["pass"] for q in passes]
ax[0].plot(xs, [q["best"][0][1] for q in passes], "o-", color="tab:green", label="best fit, against the search reference")
ax[0].plot(xs, [q["best"][0][2] for q in passes], "s--", color="tab:blue", label="same setting, against a held-out reference")
ax[0].axhspan(min(noise), max(noise), color="gray", alpha=0.25, label="two random-looking streams (8 pairs)")
ax[0].set_xlabel("pass")
ax[0].set_ylabel("misfit chi2 over seven causal-set statistics (lower = closer)")
ax[0].set_xticks(xs)
ax[0].set_title("A. The search finds a 'closer' fit,\nbut the held-out reference shows it is luck")
ax[0].legend(fontsize=8)
allv = sorted(cache.items(), key=lambda kv: kv[1][0])
sc = [v[0] for _, v in allv]
cols = ["tab:red" if (c[0] == "number" and c[1] < 10) else "tab:orange" if (c[0] == "switches" and c[3] == "with dial 0")
        else "tab:blue" for c, _ in allv]
ax[1].scatter(range(len(sc)), np.maximum(sc, 0.1), c=cols, s=14)
ax[1].set_yscale("log")
ax[1].axhspan(min(noise), max(noise), color="gray", alpha=0.25)
ax[1].set_xlabel(f"all {len(sc)} settings scored, closest first")
ax[1].set_ylabel("misfit chi2 (log scale)")
ax[1].set_title("B. Only the 8-bit seeds (red) and the word that fires dial 0\n(orange) stand out; the rest sit in the noise band")
fig.tight_layout()
fig.savefig("figures/ps5_iterative_fit.png", dpi=120)
print(f"done {time.time() - t0:.1f} s")
