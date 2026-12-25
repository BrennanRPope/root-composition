"""4.5.6.2: a clump of energy in a row whose meetings pass on what they hold, read by the tie of a stretch (about 40 s)."""
import json, os
from concurrent.futures import ProcessPoolExecutor
import numpy as np
import mpmath as mp
from part_ties import filled, filled_exact, layer, packet, predicted, slope_matrix, tie

here = os.path.dirname(os.path.abspath(__file__)); n_pass = n = 0
def check(name, ok, info=""):
    global n_pass, n
    n += 1; n_pass += bool(ok); print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)

PACKETS = [(.2, 6, .5, "R"), (.12, 8, .5, "R"), (.2, 6, .3, "L"), (.3, 5, .7, "both"), (.15, 10, .5, "both"), (.25, 5, .15, "R")]
SHARES = 10.0 ** np.arange(-9, .01, .5)                 # how much of the clump is there


def slopes(job):
    """For each packet: energy, measured change per share for a vanishing share, predicted change, and the change at real shares."""
    L, t = job; mp.mp.dps = 60
    K, C, out = slope_matrix(filled_exact(L, mp.mpf(t))), filled(L, t), []
    for p, w, x, way in PACKETS:
        A, density, E = packet(L, t, p, w, x * L, way); a0 = tie(C)
        real = [tie(C + s * np.outer(A, A.conj())) - a0 for s in SHARES] if t == 0 else []
        out.append(dict(L=L, t=t, E=E, x=x, w=w, way=way, inside=float((abs(A) ** 2).sum()), slope=float((A.conj() @ K @ A).real),
                        predicted=predicted(density, L), real=real))
    return out


def from_untied(t, n=800, T=1200):
    """Start with whole cells, no links, and let every pair meet with turn t."""
    C = np.diag(np.tile([1., 1, 0, 0], n // 4)); out = []
    for s in range(1, T + 1):
        C = layer(C, np.full(n // 2, t), (s - 1) % 2)
        if s in (T // 4, T // 2, T): out.append([tie(C[:L, :L]) for L in (20, 40, 80)])
    return out


def main():
    # 1. the empty row
    ring, worst = 200, 0
    for t in (0, .1, .7):
        C = filled(ring, t, ring // 2); D = layer(C, np.full(ring // 2, t), 0); G = np.ones(ring); G[0] = -1   # the ring's one sign
        D = G[:, None] * layer(G[:, None] * D * G, np.full(ring // 2, t), 1) * G
        worst = max(worst, abs(D - C).max(), abs(C @ C - C).max())
    check("T1a the empty row is settled and two layers of meetings leave it as it was, at turns 0, 0.1 and 0.7", worst < 1e-12, f"largest change {worst:.0e}")
    Ls = np.array([20, 40, 80, 140, 200]); S = np.array([tie(filled(L, 0)) for L in Ls]); fit = np.polyfit(np.log(Ls), S, 1)[0]
    check("T1b at turn 0 its tie grows as two thirds of ln L, far below the cap", abs(fit / (2 / 3) - 1) < .03,
          f"fitted {fit:.4f}; tie at 200 cells {S[-1]:.2f}, cap {200 * np.log(2):.0f}")
    # paper: steps inside a stretch
    rng = np.random.default_rng(0); C = filled(120, .3, 60); L = 40; a0, move = tie(C[:L, :L]), []
    for lo, hi in ((6, 30), (30, 50)):                      # inside the stretch 0..39, then across its edge
        D = C
        for s in range(12): D = layer(D, rng.uniform(0, 3, (hi - lo) // 2 - s % 2), lo + s % 2)
        move.append(tie(D[:L, :L]) - a0)
    check("T0 a clump of 138 extra partly tying meetings inside a stretch leaves its tie alone; the same across the edge doesn't",
          abs(move[0]) < 1e-9 and abs(move[1]) > .1, f"changes {move[0]:.0e} and {move[1]:.2f}")
    with ProcessPoolExecutor(4) as ex:
        jobs = [(40, 0), (60, 0), (40, .005), (40, .02), (40, .05), (40, .1)]; turns = (.4, .8, 1.2)
        A, B = ex.map(slopes, jobs), ex.map(from_untied, turns); A, B = [r for a in A for r in a], list(B)
    # 2. from an untied start
    check("T2 from an untied start the ties climb until they are in proportion to the length: doubling 40 cells to 80 nearly doubles the tie",
          all(b[-1][2] / b[-1][1] > 1.75 for b in B), "ratios " + ", ".join(f"{b[-1][2] / b[-1][1]:.2f} at turn {t}" for t, b in zip(turns, B)))
    # 3. a very small share
    flat = [r for r in A if r["t"] == 0]; ratio = [r["slope"] / r["predicted"] for r in flat]
    check("T3 a very small share: the change is 2 pi E (R^2 - x^2) / 2R within 10%, nothing fitted, for 12 packets of different energy, width, place, direction",
          all(abs(q - 1) < .1 for q in ratio), f"measured over predicted {min(ratio):.3f} to {max(ratio):.3f}; changes per share {min(r['slope'] for r in flat):.1f} to {max(r['slope'] for r in flat):.1f}")
    # 4. a real share
    h = lambda s: -s * np.log(s) - np.where(s < 1, (1 - s) * np.log(np.maximum(1 - s, 1e-300)), 0)
    over = max(max(np.array(r["real"]) - h(SHARES)) for r in flat); early, half = [], []
    for r in flat:
        q = np.array(r["real"]) / SHARES / r["slope"]; early.append(-np.interp(-.9, -q, np.log(SHARES)) / r["slope"])
        half.append(-np.interp(-.5, -q, np.log(SHARES)) / r["slope"])
    check("T4a a real share: a tenth of the proportion is lost once the share is near e^(-slope), half of it by about the square root of that",
          .7 < min(early) and max(early) < 1.4 and .3 < min(half) and max(half) < .6,
          f"a tenth lost at shares e^(-{max(early):.2f} slope) to e^(-{min(early):.2f} slope), half at e^(-{max(half):.2f} slope) to e^(-{min(half):.2f} slope)")
    N = 240; C = filled(N, 0, N // 2); I, O = np.s_[:40, :40], np.s_[40:, 40:]; b0, gap, plain = (tie(C[I]), tie(C[O])), [], []
    for p, w, x, way in PACKETS:                            # inside and outside together make the whole row
        v = packet(N, 0, p, w, x * 40, way, N // 2)[0]
        for s in SHARES:
            D = C + s * np.outer(v, v.conj()); di, do = tie(D[I]) - b0[0], tie(D[O]) - b0[1]; gap.append(di - do - h(s)); plain.append(di - h(s))
    check("T4b the change never passes the clump's own entropy h(s) plus what its tail adds outside; h(s) alone, as set down, is passed", max(gap) < 1e-9 < max(plain),
          f"passed by up to {max(plain):.2f}, by the packets that reach over an edge")
    # 5. a mass
    drift = {t: max(abs(r["slope"] / r["predicted"] - 1) for r in A if r["t"] == t and r["L"] == 40) for _, t in jobs}
    check("T5 a turn acts as a mass: within 10% at turn times R = 0.1, off by more at 1 and 2", drift[.005] < .1 < drift[.05] < drift[.1],
          "; ".join(f"turn x R = {20 * t:g}: {d:.0%}" for t, d in drift.items()))
    print(f"\n{n_pass}/{n} pass")
    json.dump(dict(L=Ls.tolist(), S=S.tolist(), shares=SHARES.tolist(), packets=A, untied=dict(zip(map(str, turns), B))),
              open(os.path.join(here, "results.json"), "w"), indent=0)


if __name__ == "__main__":
    main()
