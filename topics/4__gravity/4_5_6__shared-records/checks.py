"""4.5.6: does what two regions share act like a distance, and does it agree with order and counting?

  S1 to S4  shared entries as a distance; copies against ties.
  H1 to H6  one history of meetings, read two ways: how strongly the stretch between two places is tied to the rest, and
            how much past the two places share.
  G1        the same two readings on the fair grid of 4.4.32.
"""
import itertools, json, math, os, time
import numpy as np
import history as hy

here = os.path.dirname(os.path.abspath(__file__))
res, n_pass, n = {}, 0, 0


def check(name, ok, info=""):
    global n_pass, n
    n += 1; n_pass += bool(ok)
    print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)


rng = np.random.default_rng(456)

# S1. The distance and its slack on random logs (the theorem is in Lean).
E = rng.random((300, 5, 60)) < rng.random((300, 5, 1))
ok = all((A ^ C).sum() + 2 * ((A ^ B) & (B ^ C)).sum() == (A ^ B).sum() + (B ^ C).sum()
         for logs in E for A, B, C in itertools.permutations(logs, 3))
check("S1 apart(A,C) + 2 x detour = apart(A,B) + apart(B,C) on 18000 triples of random logs", ok)

# S2. The same formula read on full ties fails: A tied to B by one strand, B tied to C by another.
S = {"A": 1, "B": 2, "C": 1, "AB": 1, "BC": 1, "AC": 2}
d = lambda x, y: 2 * S["".join(sorted(x + y))] - S[x] - S[y]
check("S2 'sizes less twice the shared amount' is no distance for ties: d(A,B) + d(B,C) < d(A,C)", d("A", "B") + d("B", "C") < d("A", "C"),
      f"d(A,B) = {d('A','B')}, d(B,C) = {d('B','C')}, d(A,C) = {d('A','C')}")

# S3. Monogamy of what is shared: ties made by meetings give I(A:BC) >= I(A:B) + I(A:C); copies give the reverse.
small = hy.history(12, [0] * 8, rng)
G, _ = hy.ranks(small, rng)
def ent(cells):
    cells = sorted(cells)
    return hy.rank(G[:, [x for c in cells for x in (2 * c, 2 * c + 1)]].copy()) - len(cells) if cells else 0
worst, strict = 0, 0
for _ in range(150):
    lab = rng.integers(0, 4, 12); A, B, C = ([i for i in range(12) if lab[i] == k] for k in range(3))
    i3 = ent(A) + ent(B) + ent(C) - ent(A + B) - ent(B + C) - ent(A + C) + ent(A + B + C)
    worst = max(worst, i3); strict += i3 < 0
check("S3 ties pass the geometry test on 150 random splits of 12 cells (I3 <= 0)", worst <= 0, f"{strict} of 150 strictly")
tri = [((A & B).sum() + (A & C).sum(), (A & (B | C)).sum(), (A & B & C).sum()) for A, B, C in (l[:3] for l in E)]
check("S4 copies never pass it with room to spare: shared(A,B) + shared(A,C) - shared(A, B or C) = held by all three >= 0",
      all(x - y == z >= 0 for x, y, z in tri))

# H1. Cheapest cuts are the exact entropies, births included.
bad = 0
for g in (0, .03, .08):
    h = hy.history(36, [g] * 12, rng); _, a = hy.ranks(h, rng); bad += a != hy.Cuts(h).to_start().tolist()
check("H1 the cheapest cut is the exact entropy of every region, in three histories (whole numbers mod a prime)", bad == 0)


# H2 to H6. Two readings of one history, for two places a gap apart in the last layer.
#   tie   the entropy of the stretch of cells between them: how strongly that stretch is tied to everything else.
#   count the meetings in the past of both.
def two_readings(growth, cells, gaps, seeds):
    tie, cnt, touch, side = [], [], [], []
    for _ in range(seeds):
        h = hy.history(cells, growth, rng); n_top, o = h[-1][0], h[-1][1]; cut = hy.Cuts(h); S0 = cut.to_start()
        mids = [c - (c - o) % 2 for c in (n_top // 2 - gaps[-1] // 2 + k for k in range(-60, 61, 30))]
        D = cut.between([c + 1 for c in mids])
        for k, c in enumerate(mids):
            p = hy.past(h, c); q = [hy.past(h, c + g) for g in gaps]
            tie.append([D[k][c + g + 1] for g in gaps]); cnt.append([hy.shared(p, x) for x in q]); side.append(S0[c + 1])
            touch.append([next((t for t, (x, y) in enumerate(zip(p, w)) if x[1] >= y[0]), len(growth)) for w in q])
    return np.array(tie), np.array(cnt), np.array(touch), np.array(side)


T = 80; gaps = list(range(0, 141, 20))
tie, N, _, side = two_readings([0] * T, 700, gaps, 1)
hh = np.array([T - g // 2 for g in gaps])
check("H2 flat, exactly at every gap: the tie of the stretch between is the gap itself, and the shared past holds "
      "h(h + 1)/2 meetings, h = age - tie/2",
      (tie == np.array(gaps)).all() and (N == hh * (hh + 1) // 2).all() and (side == T).all(),
      f"ties {tie[0].tolist()}, counts {N[0].tolist()}")
res["flat"] = dict(gaps=gaps, tie=tie[0].tolist(), count=N[0].tolist())
# strong ties: I(left : right) = S(left) + S(right) - S(between) = 2 x age - gap


def fit(model, data):
    """The growth rate whose prediction is nearest the data."""
    return min((k / 5000 for k in range(0, 201)), key=lambda g: float(np.sum((np.array(model(g)) - data) ** 2)))


for code, name, growth, seeds in (("H3", "steady", [.01] * T, 8), ("H4", "stops", [.02] * (T // 2) + [0] * (T // 2), 8)):
    tie, N, touch, _ = two_readings(growth, 600, gaps, seeds)
    met = touch < T
    off = np.abs(tie / 2 - touch)[met].max()
    pred = np.array([hy.predicted(growth, g) for g in gaps]); depth = T - pred[:, 0]; I, C = tie.mean(0), N.mean(0)
    res[name] = dict(gaps=gaps, tie=I.tolist(), count=C.tolist(), depth=depth.tolist(), N=pred[:, 1].tolist())
    check(f"{code} a growing row ({name}): half the tie is how many layers back the two pasts first touch (within 2), "
          "place by place, and both readings follow the known expansion with nothing fitted",
          off < 2 and np.abs(I / 2 - depth).max() < 2 and np.abs(C - pred[:, 1]).max() < .05 * pred[0, 1],
          f"tie/2 against layers: worst {off}; against the formula: {np.abs(I / 2 - depth).max():.1f} of {T} layers "
          f"(a flat reading misses by {np.abs(I / 2 - np.array(gaps) / 2).max():.0f}); count: {np.abs(C - pred[:, 1]).max() / pred[0, 1]:.3f} of the whole")
    if name == "steady":
        g_tie = fit(lambda g: [T - hy.predicted([g] * T, x)[0] for x in gaps], I / 2)
        g_cnt = fit(lambda g: [hy.predicted([g] * T, x)[1] for x in gaps], C)
        res["rates"] = dict(tie=g_tie, count=g_cnt, true=.01)
        check("H5 the expansion rate read from ties and from counting agree (each fitted alone; the known rate is 0.0100)",
              abs(g_tie - .01) < .0015 and abs(g_cnt - .01) < .0015,
              f"ties {g_tie:.4f}, counting {g_cnt:.4f}; spacetime curvature 2 x rate^2: {2 * g_tie ** 2:.2e}, {2 * g_cnt ** 2:.2e}, known 2.00e-04")

# H6. The miss that found the right reading: the tie between two whole sides, S(left) + S(right) - S(between), runs low.
out = []
for g, t in ((.0025, 240), (.005, 200), (.01, 120), (.02, 80)):
    v = []
    for _ in range(3):
        h = hy.history(3 * t, [g] * t, rng); S0 = hy.Cuts(h).to_start(); m = len(S0) // 2; v.append(S0[m - 40:m + 40].mean() / t)
    out.append((g, float(np.mean(v)), (1 - float(np.mean(v))) / math.sqrt(g)))
res["births"] = out
check("H6 a cut that runs back to the start slips through births: short by about 0.6 x sqrt(growth a layer), fading as births get rare",
      all(.4 < c < .9 for _, _, c in out) and out[0][1] > out[-1][1], "; ".join(f"{g}: {s:.3f} of the age" for g, s, _ in out))

# G1. The fair grid of 4.4.32 with strands along its steps 1 and phi^2, seen from the frame halfway between them.
phi, r5 = (1 + 5 ** .5) / 2, 5 ** .5
tt = 60.0; k = np.arange(-400, 401); a, b = np.meshgrid(k, k); s = math.sqrt(phi ** 2)      # boost that makes the steps mirror images
u, v = (a + b * phi) / s, (a + b * (1 - phi)) * s
ev = lambda L: int(((u <= tt - L / 2 + 1e-9) & (v <= tt - L / 2 + 1e-9) & (u + v >= 0)).sum())   # tips at (tt, -L/2), (tt, L/2)
rows = [(L, ev(L), 2 * (tt - L / 2) ** 2 / r5, 2 * min(L, tt / (r5 / 2))) for L in (0, 20, 40, 60, 80, 100)]
res["golden"] = rows
check("G1 on the fair grid counting still gives the gap (N = 2h^2/sqrt 5), but the tie stops growing at 1/sqrt 5 of light's reach",
      all(abs(N - p) < .03 * rows[0][2] for _, N, p, _ in rows) and rows[3][3] == rows[5][3] and rows[5][1] > 0,
      "gap, shared events, tie: " + "; ".join(f"{L}: {N}, {I:.0f}" for L, N, _, I in rows))

print(f"\n{n_pass}/{n} pass")
json.dump(res, open(os.path.join(here, "results.json"), "w"), indent=1)
