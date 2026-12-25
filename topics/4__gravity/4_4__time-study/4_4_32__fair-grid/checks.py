"""Checks for page 4.4.32: a whole-number grid fair to every observer, what it does to waves, and curvature from order
and counts. Run through the repo's runner: python3 tools/run_checks.py <this file>. Needs only numpy; about 20 s."""
import itertools
import json
import numpy as np
import fairgrid as fg

rng = np.random.default_rng(20261224)
results, saved = [], {}


def check(name, ok, detail):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: {detail}", flush=True)


# ================================================================ F: is the count fair?
# F1 the step size is a whole number, never 0, and multiplying by phi^2 maps the grid onto itself
R = range(-40, 41)
sizes = {fg.norm(a, b) for a in R for b in R if (a, b) != (0, 0)}
unit_ok = all(fg.norm(a + b, a + 2 * b) == fg.norm(a, b) for a in R for b in R)   # (a + b phi) phi^2
one_ok = all(fg.norm(b, a + b) == -fg.norm(a, b) for a in R for b in R)            # (a + b phi) phi
check("F1 on the golden grid every step has a whole-number size T² − X² = a² + ab − b² that is never 0, multiplying by φ² keeps it (a boost onto itself) and by φ flips its sign",
      0 not in sizes and unit_ok and one_ok, f"{len(R)**2 - 1} steps, smallest size {min(abs(s) for s in sizes)}; the boost has rapidity 2 ln φ = {2*fg.LNPHI:.4f}")

# F2 counts in light-aligned regions, every boost
saved["count"] = {}
worst = 0
for A in (100, 1000):
    for eta in np.arange(0, 5.01, 0.5):
        g, s = [], []
        for _ in range(200):
            x, y = rng.uniform(0, 1000, 2)
            l = (A * fg.S5) ** 0.5
            g.append(fg.count_golden(x, y, l * np.exp(eta), l * np.exp(-eta)) - A)
            l = (A * 2) ** 0.5
            s.append(fg.count_square(x, y, l * np.exp(eta), l * np.exp(-eta)) - A)
        worst = max(worst, np.abs(g).max())
        saved["count"][f"{A},{eta:.1f}"] = [float(np.std(g)), float(np.sqrt(np.mean(np.square(s))))]
c = saved["count"]
check("F2 in one space direction the golden grid's count stays within a few events of the area in every frame; the square grid's goes wild; random events miss by √area",
      worst <= 4 and c["1000,5.0"][1] > 300,
      f"area 1000, rapidity 0 / 2 / 5: golden misses by {c['1000,0.0'][0]:.1f} / {c['1000,2.0'][0]:.1f} / {c['1000,5.0'][0]:.1f}, square by {c['1000,0.0'][1]:.0f} / {c['1000,2.0'][1]:.0f} / {c['1000,5.0'][1]:.0f}, random {1000**.5:.0f}; worst golden miss {worst}")

# F3 no step on a light ray in 2+1 and 3+1: descent. If the size is 0 every entry is divisible by the same prime.
d3 = all(all(q % 3 == 0 for q in p[:2]) for p in itertools.product(range(3), repeat=2) if (p[0]**2 + p[1]**2) % 3 == 0)
sq = np.arange(8) ** 2
x, y, z, t = np.meshgrid(*[np.arange(8)] * 4, indexing="ij")
zero = (sq[x] + sq[y] + sq[z] - 7 * sq[t]) % 8 == 0
d4 = bool(np.all((x[zero] % 2 == 0) & (y[zero] % 2 == 0) & (z[zero] % 2 == 0) & (t[zero] % 2 == 0)))
check("F3 the grids with size 3t² − x² − y² and 7t² − x² − y² − z² have no step on a light ray: a zero would make every entry divisible by 3 (or by 2), again and again, so all are 0",
      d3 and d4, "remainders mod 3 (9 cases) and mod 8 (4096 cases)")

# F4 so no frame can squash them: the longest step of a reduced basis stays bounded; the cubic grid's grows
saved["steps"] = {}
for D, good in ((3, 3), (4, 7)):
    for s in (1, good):
        B0 = fg.grid_basis(D, s)
        for eta in range(0, 9):
            v = []
            for _ in range(25):
                n = rng.normal(size=D - 1)
                n /= np.linalg.norm(n)
                if s == 1:                      # the cubic grid along a direction with light steps
                    n = np.eye(D - 1)[0]
                v.append(np.linalg.norm(fg.reduce_basis(B0 @ fg.boost(D, eta, n)), axis=1).max())
            saved["steps"][f"{D},{s},{eta}"] = float(max(v))
st = saved["steps"]
fair = max(v for k, v in st.items() if k.split(",")[1] != "1")
check("F4 in two and three space directions, whatever the boost, these grids keep a set of short steps; the cubic grid's shortest set grows without bound along its light steps",
      fair < 3 and st["4,1,8"] > 500, f"longest step up to rapidity 8: fair grids {fair:.2f}, cubic grid {st['4,1,8']:.0f} (cell volume 1)")

# F5 counts in round causal diamonds in 2+1 and 3+1
saved["diamond"] = {}
for D, good in ((3, 3), (4, 7)):
    for s in (1, good):
        B0 = fg.grid_basis(D, s)
        for V in (100, 1000, 6000):
            for eta in (0, 1, 3, 5):
                h, e = fg.diamond_height(D, V), []
                for _ in range(24):
                    n = rng.normal(size=D - 1)
                    n /= np.linalg.norm(n)
                    B = fg.reduce_basis(B0 @ fg.boost(D, eta, n))
                    if np.linalg.norm(B, axis=1).max() > 40:
                        continue                # too stretched to count directly; F4 already shows it
                    e.append(fg.count_diamond(B, h, rng.uniform(size=D) @ B) - V)
                saved["diamond"][f"{D},{s},{V},{eta}"] = float(np.sqrt(np.mean(np.square(e)))) if len(e) > 5 else None
d = saved["diamond"]
moving = [d[f"{D},{s},{V},{e}"] / V ** 0.5 for D, s in ((3, 3), (4, 7)) for V in (1000, 6000) for e in (1, 3, 5)]
check("F5 in two and three space directions the fair grid counts volume better than random events do, at every rapidity tried away from its own rest frames",
      max(moving) < 0.5, f"miss as a share of random's √volume: at most {max(moving):.2f}; 3+1, volume 6000: {d['4,7,6000,1']:.0f}, {d['4,7,6000,3']:.0f}, {d['4,7,6000,5']:.0f} at rapidity 1, 3, 5, random {6000**.5:.0f}")
rest = [d[f"4,7,{V},0"] / V ** 0.5 for V in (100, 1000, 6000)]
check("F6 (a miss, kept) seen exactly from one of its own rest frames the 3+1 grid lies in flat layers, and its count misses by more than random's, a fixed multiple of √volume",
      min(rest) > 1.5, "miss ÷ √volume at volume 100, 1000, 6000: " + ", ".join(f"{r:.1f}" for r in rest))

# F7 four space directions and up: a light step always exists (Meyer); here for the diagonal family, by four squares
def four_squares(s):
    r = range(int(s ** 0.5) + 1)
    return next(((a, b, c, e) for a in r for b in r for c in r for e in r if a*a + b*b + c*c + e*e == s), None)
found = [four_squares(s) for s in range(1, 200)]
check("F7 with four space directions the grids s·t² − w² − x² − y² − z² all have a step on a light ray (every whole number is a sum of four squares); Meyer's theorem says the same of every whole-number size rule in five or more variables",
      all(f is not None for f in found), f"s = 1 to 199; for s = 7: t = 1, (w, x, y, z) = {found[6]}")

# ================================================================ W: do the log's waves run on it?
u = np.array([a + b * fg.PHI for a in range(-60, 61) for b in range(-60, 61)])
gap = np.diff(np.sort(u)).min()
check("W1 no light ray meets two events of the golden grid, so there is nothing for an exact light wave to be copied from",
      gap > 1e-3, f"smallest gap between the light coordinates of {len(u)} events: {gap:.4f}")

p = 2 ** 31 - 1


def run_log(W, seed):
    """The log's own rule on the steps α = 1 and β = φ²: L(x+α+β) ∘ L(x) = L(x+α) ∘ L(x+β), on lifts m = 1 + kL mod p."""
    r, m = np.random.default_rng(seed), {}
    for i in range(W):
        m[i, 0], m[0, i] = int(r.integers(1, p)), int(r.integers(1, p))
    for i in range(1, W):
        for j in range(1, W):
            m[i, j] = m[i - 1, j] * m[i, j - 1] * pow(m[i - 1, j - 1], -1, p) % p
    return m
m = run_log(40, 1)
back = {(i, 39): m[i, 39] for i in range(40)} | {(39, i): m[39, i] for i in range(40)}
for i in range(38, -1, -1):
    for j in range(38, -1, -1):
        back[i, j] = back[i + 1, j] * back[i, j + 1] * pow(back[i + 1, j + 1], -1, p) % p
speeds = [float(np.tanh(n * fg.LNPHI)) for n in range(1, 7)]
saved["speeds"] = speeds
check("W2 the log's own rule does run on the golden grid, with steps 1 and φ², and undoes exactly; but its waves travel along those steps, slower than light",
      back == m and abs(speeds[0] - 1 / fg.S5) < 1e-12,
      f"1600 values rebuilt with none wrong; wave speed {speeds[0]:.3f} of light, and with longer steps 1 and φ^2n: " + ", ".join(f"{s:.4f}" for s in speeds[1:]))

# W3 in the frame where the two wave speeds match, the finite list of steps a rule may read sets a top speed below 1
def step_speed(a, b):
    uu, vv = a + b * fg.PHI, a + b * fg.PSI
    return abs((uu - vv) / (uu + vv))
best = {}
for reach in (3, 10, 30, 100):
    best[reach] = max(step_speed(a, b) for a in range(-reach, reach + 1) for b in range(-reach, reach + 1) if fg.norm(a, b) > 0)
check("W3 a rule that reads a finite list of cells inside its past light cone has a top speed below light's on a fair grid, since each step is; longer lists come nearer",
      all(v < 1 for v in best.values()) and best[100] > best[3], "fastest step inside the cone, cells up to 3, 10, 30, 100 away: " + ", ".join(f"{v:.6f}" for v in best.values()))

# W4 two events neither of which is before the other can be written in either order
r2 = np.random.default_rng(4)
order2 = sorted(((i, j) for i in range(1, 40) for j in range(1, 40)), key=lambda q: (q[0], q[1]))
rand = sorted(order2, key=lambda q: (q[0] + q[1], r2.random()))
def write_in(order):
    w = {q: v for q, v in m.items() if 0 in q}
    for i, j in order:
        w[i, j] = w[i - 1, j] * w[i, j - 1] * pow(w[i - 1, j - 1], -1, p) % p
    return w
check("W4 writing cells that are side by side in any order gives the same values (relativity's half of the pair test)",
      write_in(order2) == write_in(rand) == m, "row by row and in a shuffled order that respects before and after: 1521 written values, none different")

# W5 whole-number powers: with one row below, a rule whose waves neither grow nor die copies along grid steps only
found = set()
for co in itertools.product(range(-3, 4), repeat=5):
    q = np.linspace(0, 2 * np.pi, 97)
    if any(co) and np.abs(sum(cc * np.exp(1j * q * i) for i, cc in enumerate(co))).max() <= 2 + 1e-9:
        found.add(tuple(sorted(abs(cc) for cc in co if cc)))
check("W5 with whole-number powers and one row in between, the only rules whose waves neither grow nor die have one or two cells in that row, so waves run along grid steps; a round light cone needs roots",
      found == {(1,), (2,), (1, 1)}, f"all 16806 rules with powers −3 to 3 on five cells; the powers left are {sorted(found)}")

# ================================================================ C: curvature from order and counts
flat = []
gu, gv = fg.golden_patch(100000)
for eta in (0, 0.7):
    for _ in range(30):
        a, b = 0.2 * np.exp(eta), 0.2 * np.exp(-eta)
        x0, y0 = rng.uniform(0, 1 - a), rng.uniform(0, 1 - b)
        q = (gu > x0) & (gu < x0 + a) & (gv > y0) & (gv < y0 + b)
        flat.append(36 * (fg.ordered_share(gu[q], gv[q]) - 0.5))
rnd = [36 * (fg.ordered_share(rng.random(4000), rng.random(4000)) - 0.5) for _ in range(60)]
saved["flat"], saved["random"] = flat, rnd
check("C1 flat control: on the golden grid order and counts give curvature 0, far more sharply than random events can",
      abs(np.mean(flat)) < 0.01 and np.std(flat) < 0.05 * np.std(rnd), f"(curvature × area) in diamonds of about 4000 events: golden {np.mean(flat):+.4f} ± {np.std(flat):.4f}, random {np.mean(rnd):+.3f} ± {np.std(rnd):.3f}")
su = 36 * (fg.ordered_share(gu ** 2, np.sin(1.5 * gv)) - 0.5)
check("C2 crowding is not curvature: squeezing the events along each light direction on its own changes the density a lot and the curvature not at all",
      abs(su) < 0.01, f"density varies by more than 100 times; curvature × area {su:+.4f}")

N = 40000393
tmax = 2.2
P = fg.whole_events(N, int(N ** 0.5 * np.sinh(tmax) / 3 ** 0.5))
eta_, th = fg.light_coords(P, N)
rho = len(P) / (4 * np.pi * np.sinh(tmax))          # events per unit area when the curvature is 1
# the order is a whole-number test: q - p has negative size and larger z
i = rng.integers(len(P), size=(40000, 2))
dP = P[i[:, 1]] - P[i[:, 0]]
q = dP[:, 0] ** 2 + dP[:, 1] ** 2 - 3 * dP[:, 2] ** 2
whole = (q < 0) & (dP[:, 2] > 0)
dth = np.angle(np.exp(1j * (th[i[:, 1]] - th[i[:, 0]])))
light = (eta_[i[:, 1]] - eta_[i[:, 0]]) > np.abs(dth)
anti = (eta_[i[:, 1]] - eta_[i[:, 0]]) > np.pi - np.abs(dth)   # past the far side: no straight path joins them
check("C3 whole points on x² + y² − 3z² = N are events of a curved 1+1 spacetime (de Sitter), and which comes first is a whole-number test",
      np.array_equal(whole, light & ~(light & (q >= 0))) and np.all(anti[light & ~whole]),
      f"N = {N}: {len(P)} events; 40000 pairs, the test agrees with the light cones wherever a straight path joins the two")

est, four, share, cnt = [], [], [], []
cand = np.where(np.abs(eta_) < 1.3)[0]
while len(est) < 80:
    a, b = rng.choice(cand, 2)
    if eta_[b] < eta_[a]:
        a, b = b, a
    dd = np.angle(np.exp(1j * (th[b] - th[a])))
    dot = (P[a][0] * P[b][0] + P[a][1] * P[b][1] - 3 * P[a][2] * P[b][2]) / N
    if abs(dd) >= eta_[b] - eta_[a] or dot <= 1:
        continue
    V = 4 * np.log(np.cosh(np.arccosh(dot) / 2))    # known area of the diamond, used only for the last check
    if not 0.8 < V < 3:
        continue
    ang = np.angle(np.exp(1j * (th - th[a])))
    U, W = eta_ - eta_[a] + ang, eta_ - eta_[a] - ang
    s = (U > 0) & (W > 0) & (U < U[b]) & (W < W[b])
    U, W = U[s], W[s]
    n = len(U)
    f = fg.ordered_share(U, W)
    est.append(fg.curvature_from_share(n, f) * rho)
    share.append((V, f))
    cnt.append(n / (rho * V))
    q4 = []
    for kk in rng.choice(n, 30):
        F_, P_ = int(((U > U[kk]) & (W > W[kk])).sum()), int(((U < U[kk]) & (W < W[kk])).sum())
        R_ = int(((U > U[kk]) & (W < W[kk])).sum())
        L_ = n - 1 - F_ - P_ - R_
        if min(F_, P_, R_, L_) > n / 20:
            q4.append(fg.curvature_from_four(F_, P_, R_, L_) * rho)
    four.append(float(np.nanmean(q4)))
saved["est"], saved["four"], saved["share"] = est, four, share
se = np.std(est) / len(est) ** 0.5
check("C4 the share of ordered pairs and the count alone give back the curvature, with its sign",
      abs(np.mean(est) - 1) < 0.04, f"recovered ÷ known = {np.mean(est):.3f} ± {se:.3f} (one diamond scatters by {np.std(est):.3f}; 80 diamonds of 5900 to 22000 events)")
check("C5 so do the four pieces two light rays cut a diamond into: flat space has future × past = left × right, and the miss is the curvature",
      abs(np.mean(four) - 1) < 0.04, f"recovered ÷ known = {np.mean(four):.3f} ± {np.std(four)/len(four)**.5:.3f}")
check("C6 the curved whole-number events count area too", abs(np.mean(cnt) - 1) < 0.01,
      f"count ÷ (density × known area) = {np.mean(cnt):.4f}, scatter {np.std(cnt):.4f}; random events would scatter by about {np.mean([1/(rho*v)**.5 for v, _ in share]):.4f}")

U, W, dens = fg.bump_events(400000)
g1, w1 = np.polynomial.legendre.leggauss(8)
grid = np.linspace(-0.8, 0.8, 17)
h, E, T = 0.16, [], []
for x0 in grid:
    for y0 in grid:
        q = (np.abs(U - x0) < h) & (np.abs(W - y0) < h)
        n = int(q.sum())
        E.append(36 * (fg.ordered_share(U[q], W[q]) - 0.5) / n * dens)
        X, Y = x0 + h * g1[:, None], y0 + h * g1[None]
        w = w1[:, None] * w1[None] * (1 - g1[:, None] ** 2) * (1 - g1[None] ** 2) * fg.om(X, Y)
        T.append((fg.bump_curvature(X, Y) * w).sum() / w.sum())
E, T = np.array(E), np.array(T)
saved["bump_est"], saved["bump_true"] = E.tolist(), T.tolist()
check("C7 where a crowd of events makes the curvature change from place to place, order and counts give back its map, both signs",
      np.corrcoef(E, T)[0, 1] > 0.99, f"289 places, events slid from the golden grid: correlation {np.corrcoef(E, T)[0, 1]:.4f}, typical miss {np.sqrt(np.mean((E - T)**2)):.3f} on a range of {T.min():.2f} to {T.max():.2f}")

with open("results.json", "w") as fh:
    json.dump(saved, fh, indent=0)
print(f"{sum(results)} of {len(results)} checks pass")
raise SystemExit(0 if all(results) else 1)
