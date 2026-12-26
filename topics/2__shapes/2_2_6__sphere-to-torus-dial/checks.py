"""DRAFT checks: a dial from the sphere to the doughnut (torus).

The dial is the classic family of tori of revolution: a unit circle whose centre sits at distance t
from the axis is spun round the axis.  t = 0: round sphere (traced twice).  0 < t < 1: spindle torus;
its outer part (the "apple") is a sphere with two dimples on the axis.  t = 1: horn torus.  t > 1: ring
torus (the doughnut).  We track two Euler numbers along the dial:
  * the topological one (V - E + F of a mesh), which can only jump;
  * the curvature one, (1/2pi) * integral of Gauss curvature over the smooth part (Gauss-Bonnet),
    computed numerically from the embedding itself (finite differences), not from a formula.
Run: python3 checks.py  ->  checks_output.txt, results.json
"""
import json, os, math
import numpy as np
np.seterr(divide="ignore")

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = []
RES = {}
def log(s=""):
    print(s); OUT.append(s)
PASS = []
def check(name, ok, detail):
    PASS.append(bool(ok)); log(f"[{'PASS' if ok else 'FAIL'}] {name}: {detail}")

# ---------- curvature from an embedding, by finite differences ----------
def curvature_integral(X, u_lo, u_hi, nu=400, nv=64, h=1e-4):
    """(1/2pi) * integral of K dA for the surface X(u, v), u in [u_lo, u_hi], v in [0, 2pi)."""
    xg, wg = np.polynomial.legendre.leggauss(nu)
    us = 0.5 * (u_hi - u_lo) * xg + 0.5 * (u_hi + u_lo); wu = 0.5 * (u_hi - u_lo) * wg
    vs = np.linspace(0, 2 * np.pi, nv, endpoint=False); wv = 2 * np.pi / nv
    U, V = np.meshgrid(us, vs, indexing="ij")
    P = X(U, V)
    Xu = (X(U + h, V) - X(U - h, V)) / (2 * h); Xv = (X(U, V + h) - X(U, V - h)) / (2 * h)
    Xuu = (X(U + h, V) - 2 * P + X(U - h, V)) / h**2
    Xvv = (X(U, V + h) - 2 * P + X(U, V - h)) / h**2
    Xuv = (X(U + h, V + h) - X(U + h, V - h) - X(U - h, V + h) + X(U - h, V - h)) / (4 * h * h)
    n = np.cross(Xu, Xv, axis=0); area = np.linalg.norm(n, axis=0); n = n / area
    E, F, G = (Xu * Xu).sum(0), (Xu * Xv).sum(0), (Xv * Xv).sum(0)
    L, M, N = (Xuu * n).sum(0), (Xuv * n).sum(0), (Xvv * n).sum(0)
    K = (L * N - M * M) / (E * G - F * F)
    return float((K * area * wu[:, None] * wv).sum() / (2 * np.pi))

def torus_map(t):
    def X(u, v):
        rho = t + np.cos(u)
        return np.array([rho * np.cos(v), rho * np.sin(v), np.sin(u)])
    return X

def apple_range(t):
    """Outer part (rho >= 0): u in [-u0, u0], u0 = arccos(-t).  Whole torus if t >= 1."""
    return (-math.acos(-t), math.acos(-t)) if t < 1 else (-math.pi, math.pi)

def chi_curv_formula(t):
    return 2 * math.sqrt(1 - t * t) if t < 1 else 0.0

# ---------- C1, C2: Gauss-Bonnet along the dial ----------
ts = [0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, math.sqrt(3) / 2, 0.9, 0.95, 0.98, 0.99, 0.999]
rows = []
for t in ts:
    lo, hi = apple_range(t); val = curvature_integral(torus_map(t), lo, hi)
    rows.append((t, val, chi_curv_formula(t)))
err = max(abs(a - b) for _, a, b in rows)
check("C1 curvature Euler number of the apple (sphere side, 0 <= t < 1)", err < 1e-5,
      f"numeric integral matches 2*sqrt(1 - t^2) at {len(rows)} settings, worst gap {err:.1e}")
for t, a, b in rows: log(f"     t = {t:.4f}: numeric {a:+.6f}   2*sqrt(1-t^2) = {b:+.6f}")
ring = [(t, curvature_integral(torus_map(t), -math.pi, math.pi)) for t in [1.001, 1.05, 1.2, 1.5, 2.0, 3.0]]
check("C2 curvature Euler number of the doughnut (t > 1)", max(abs(v) for _, v in ring) < 1e-6,
      "all zero: " + ", ".join(f"t={t}: {v:+.1e}" for t, v in ring))
RES["dial_numeric"] = [{"t": t, "chi_curv": a} for t, a, _ in rows] + [{"t": t, "chi_curv": v} for t, v in ring]

# ---------- C3: no jump at the horn ----------
near = [(1 - e, curvature_integral(torus_map(1 - e), *apple_range(1 - e))) for e in [1e-2, 1e-3, 1e-4, 1e-5]]
check("C3 the curvature number runs into 0 at the horn torus with no jump", abs(near[-1][1]) < 1e-2,
      ", ".join(f"t=1-{1-t:.0e}: {v:.4f}" for t, v in near) + "  (falls like 2*sqrt(2*(1-t)))")

# ---------- C4: where the rest goes: the two dimples ----------
def cone_angle_numeric(t, eps=1e-6):
    u0 = math.acos(-t); X = torus_map(t)
    apex = X(np.array(u0), np.array(0.0)); p = X(np.array(u0 - eps), np.array(0.0))
    # arc length along the meridian from the apex is eps (unit circle); circle round the axis has length 2*pi*rho
    rho = math.hypot(p[0], p[1]); return 2 * math.pi * rho / eps
cone = []
for t in [0.0, 0.3, 0.5, math.sqrt(3) / 2, 0.95, 0.99]:
    ang = cone_angle_numeric(t); defect = 1 - ang / (2 * math.pi)    # in units of a full turn
    total = chi_curv_formula(t) + 2 * defect
    cone.append({"t": t, "cone_angle_over_2pi": ang / (2 * math.pi), "defect_each": defect, "total": total})
check("C4 curvature + the two dimples' angle defects = 2 every time (topology kept)",
      all(abs(c["total"] - 2) < 1e-5 for c in cone) and all(abs(c["cone_angle_over_2pi"] - math.sqrt(1 - c["t"]**2)) < 1e-5 for c in cone),
      "; ".join(f"t={c['t']:.3f}: cone angle {c['cone_angle_over_2pi']:.4f} turn, defect {c['defect_each']:.4f} each" for c in cone))
RES["cones"] = cone

# ---------- C5: topological Euler numbers from meshes ----------
def mesh_chi(nu, nv, ident):
    """grid on (i, j), i = 0..nu (u), j mod nv (v); ident maps a grid vertex to its class."""
    faces = []
    for i in range(nu):
        for j in range(nv):
            a, b, c, d = (i, j), (i + 1, j), (i + 1, (j + 1) % nv), (i, (j + 1) % nv)
            faces += [(a, b, c), (a, c, d)]
    Fs, Es, Vs = set(), set(), set()
    for f in faces:
        g = tuple(ident(p) for p in f)
        if len(set(g)) < 3: continue           # collapsed triangle
        Fs.add(frozenset(g))
        for x, y in [(g[0], g[1]), (g[1], g[2]), (g[0], g[2])]:
            Es.add(frozenset((x, y)))
        Vs.update(g)
    return len(Vs) - len(Es) + len(Fs)
nu, nv = 24, 20
torus = mesh_chi(nu, nv, lambda p: (p[0] % nu, p[1]))                         # u wraps: doughnut
horn = mesh_chi(nu, nv, lambda p: ("pinch",) if p[0] % nu == nu // 2 else (p[0] % nu, p[1]))  # inner circle to a point
apple = mesh_chi(nu, nv, lambda p: ("N",) if p[0] == 0 else (("S",) if p[0] == nu else p))   # two dimples, ends to points
check("C5 topological Euler numbers jump in whole steps", (apple, horn, torus) == (2, 1, 0),
      f"apple (sphere with two dimples) {apple}, horn torus {horn}, doughnut {torus}")
RES["topological"] = {"apple": apple, "horn": horn, "doughnut": torus}

# ---------- C6: football (textbook cone-angle reference) ----------
def football(beta):
    def X(s, v):
        # profile with rho = beta*sin(s), arclength s, so z' = sqrt(1 - beta^2 cos^2 s)
        ss = np.linspace(0, 1, 2001)
        rho = beta * np.sin(s)
        # z by cumulative integral, evaluated pointwise via a fine quad
        z = np.vectorize(lambda x: np.trapezoid(np.sqrt(1 - (beta * np.cos(ss * x))**2), ss * x) if x != 0 else 0.0)(s)
        return np.array([rho * np.cos(v), rho * np.sin(v), z])
    return X
fb = [(b, curvature_integral(football(b), 1e-3, math.pi - 1e-3, nu=120, nv=16, h=1e-4)) for b in [1.0, 0.75, 0.5, 0.25]]
check("C6 textbook reference: a football with cone angle 2*pi*beta at both tips gives 2*beta",
      all(abs(v - 2 * b) < 2e-3 for b, v in fb), ", ".join(f"beta={b}: {v:.4f}" for b, v in fb))

# ---------- C7: products obey the law a + b + ab on reduced numbers ----------
def law(a, b, k=1.0): return a + b + k * a * b
prods = []
for t1, t2 in [(0.0, 0.5), (0.5, 0.866), (0.3, 0.95), (0.7, 1.5)]:
    c1 = curvature_integral(torus_map(t1), *apple_range(t1), nu=200, nv=32)
    c2 = curvature_integral(torus_map(t2), *apple_range(t2), nu=200, nv=32)
    # 4D Euler density of a product of surfaces is 8 K1 K2, so chi = (1/32 pi^2) * 8 * (int K1)(int K2) = c1*c2
    chi4 = (8 * (2 * math.pi * c1) * (2 * math.pi * c2)) / (32 * math.pi**2)
    prods.append((t1, t2, chi4 - 1, law(c1 - 1, c2 - 1)))
check("C7 in-between numbers still compose by the law: reduced number of X x Y = a + b + ab",
      all(abs(x - y) < 1e-9 for *_, x, y in prods),
      "; ".join(f"t=({a},{b}): {x:+.4f} vs {y:+.4f}" for a, b, x, y in prods))

# ---------- C8: the law's three marks along the dial ----------
absorb = all(abs(law(-1, x) + 1) < 1e-12 for x in np.linspace(-3, 3, 13))
t_id = math.sqrt(3) / 2
check("C8 the dial runs from +1 (sphere) through the law's identity 0 to its absorber -1 (doughnut)",
      absorb and abs(chi_curv_formula(t_id) - 1 - 0) < 1e-12 and abs(cone_angle_numeric(t_id) / (2 * math.pi) - 0.5) < 1e-5,
      "-1 o x = -1 for every x tested; reduced number 0 at t = sqrt(3)/2 = 0.8660, where each dimple's cone angle is half a turn")

# ---------- C9: the torus's cells are the three terms of the law ----------
# torus = one 0-cell, two 1-cells (a, b), one 2-cell (a x b).  Reduced counts: a = b = -1.
cells = {"wedge S1 v S1 (figure eight)": -1 + -1, "smash S1 ^ S1 = sphere": (-1) * (-1), "product S1 x S1 = doughnut": law(-1, -1)}
check("C9 doughnut = figure eight + sphere, term by term: a + b + ab with a = b = -1",
      cells["product S1 x S1 = doughnut"] == cells["wedge S1 v S1 (figure eight)"] + cells["smash S1 ^ S1 = sphere"] == -1,
      ", ".join(f"{k}: {v:+.0f}" for k, v in cells.items()))

# ---------- C10: the fractional height ladder cannot take the doughnut ----------
# B_s(a, b) = E^s(E^-s a + E^-s b), E(x) = e^x - 1; the repo builds E^s on [0, inf) only (Szekeres).
# The doughnut's reduced number is -1, and already E^-1(-1) = log(0) = -inf.
check("C10 fractional heights are not defined at the doughnut's value -1 in the repo's construction",
      np.isneginf(np.log1p(np.float64(-1.0))) and -1 < 0,
      "E^-1(-1) = ln 0 = -infinity; the regular fractional flow is built on [0, inf) only, and -1 lies outside it")


# ---------- C11: the fractional rung as a dimension dial (does it just work?) ----------
# The Euler number of the n-sphere is 1 + (-1)^n.  Sliding n smoothly gives 1 + cos(pi n) (the real part of
# 1 + e^(i pi n); the imaginary part sin(pi n) is dropped by choice).
def chi_sphere_dim(n): return 1 + math.cos(math.pi * n)
dim_vals = {n: chi_sphere_dim(n) for n in [2, 2.25, 2.5, 2.75, 3]}
# Sphere and doughnut are both 2-dimensional, so a dial that only reads dimension gives them the same value.
check("C11 the dimension rung alone: 2 at the sphere, 0 only at n = 3 (the 3-sphere), and it can't tell the doughnut from the sphere",
      abs(dim_vals[2] - 2) < 1e-12 and abs(dim_vals[3]) < 1e-12 and abs(chi_sphere_dim(2) - 0) > 1,
      ", ".join(f"n={n}: {v:.3f}" for n, v in dim_vals.items()) + "; the doughnut has n = 2 too, where the curve says 2, not 0")
RES["dim_rung"] = dim_vals

# ---------- C12: in the wave count, dimension and Euler number sit in different places ----------
# Heat trace Z(t) = sum over waves of e^(-lambda t).  For a closed surface of area A:
#   Z(t) = A/(4 pi t) + chi/6 + O(t).   Dimension sets the leading power; the Euler number is the constant.
A = 4 * math.pi
def Z_sphere(t, L=4000):
    l = np.arange(L); return float(((2 * l + 1) * np.exp(-l * (l + 1) * t)).sum())
def Z_torus(t, M=400):          # square flat torus with the same area 4*pi
    side = math.sqrt(A); m = np.arange(-M, M + 1); w = np.exp(-((2 * math.pi / side) ** 2) * m**2 * t).sum()
    return float(w * w)
heat = []
for t in [0.02, 0.01, 0.005, 0.002]:
    heat.append({"t": t, "sphere_const": Z_sphere(t) - A / (4 * math.pi * t), "torus_const": Z_torus(t) - A / (4 * math.pi * t)})
last = heat[-1]
check("C12 wave count: same leading term for sphere and doughnut of equal area, constants 1/3 and 0 (= chi/6)",
      abs(last["sphere_const"] - 1 / 3) < 2e-3 and abs(last["torus_const"]) < 1e-6,
      "; ".join(f"t={h['t']}: sphere {h['sphere_const']:.4f}, doughnut {h['torus_const']:+.1e}" for h in heat))
RES["heat"] = heat

# ---------- C13-C17: two rungs, one per direction (two different dials, turning at the same rate) ----------
def cnt(n): return 1 + math.cos(math.pi * n)          # one rung's count: Euler number of the n-sphere, slid
def red(n): return math.cos(math.pi * n)              # its reduced count a = count - 1
# C13: at whole settings the product of the two counts is the Euler number of the real product shape
known = {(1, 1): ("circle x circle = doughnut", 0), (2, 2): ("S2 x S2", 4), (2, 0): ("S2 x S0 = two spheres", 4),
         (1, 2): ("circle x S2", 0), (0, 0): ("S0 x S0 = four points", 4), (3, 1): ("S3 x circle", 0)}
ok13 = all(abs(cnt(a) * cnt(b) - v) < 1e-12 for (a, b), (_, v) in known.items())
check("C13 two rungs multiplied: at whole settings the product is the real product shape's Euler number", ok13,
      ", ".join(f"({a},{b}) {nm}: {cnt(a)*cnt(b):.0f}" for (a, b), (nm, v) in known.items()))
# C14: multiplying the counts IS the law on reduced counts, at every setting (whole or not)
rng = np.random.default_rng(1); pts = rng.uniform(0, 3, size=(200, 2))
gap14 = max(abs((cnt(x) * cnt(y) - 1) - law(red(x), red(y))) for x, y in pts)
check("C14 the law does multiply counts: count1 x count2 - 1 = a + b + ab, at 200 random settings", gap14 < 1e-12, f"worst gap {gap14:.1e}")
# C15: the sphere is not on the product grid for 2D shapes (n1 + n2 = 2)
line = [(n1, cnt(n1) * cnt(2 - n1)) for n1 in np.linspace(0, 2, 2001)]
hits = [n1 for n1, v in line if abs(v - 2) < 2e-3]
n_hit = math.acos(math.sqrt(2) - 1) / math.pi
check("C15 along two-dimensional settings (n1 + n2 = 2) the product never gives the sphere at a whole setting",
      abs(cnt(1) * cnt(1)) < 1e-12 and abs(cnt(2) * cnt(0) - 4) < 1e-12 and all(abs(h - round(h)) > 0.3 for h in hits),
      f"from 4 (two spheres, at (2,0)) to 0 (doughnut, at (1,1)); it passes 2 only at n1 = {n_hit:.3f} or {2-n_hit:.3f}, not whole: interpolation only")
# C16: same rungs, smash reading: keep only the ab term -> the sphere, exactly
check("C16 at the doughnut's own setting (1, 1), keeping only the law's ab term gives the sphere",
      abs(red(1) * red(1) - 1) < 1e-12 and all(abs(red(a) * red(b) - red(a + b)) < 1e-12 for a in range(4) for b in range(4)),
      "a = b = -1 so ab = +1 = sphere; and at whole settings ab is always the reduced count of S^(n1+n2) (smash of spheres is a sphere)")
# C17: same rate (n, n) goes from doughnut to S2 x S2, not to the sphere
diag = {n: cnt(n) ** 2 for n in [1, 1.25, 1.5, 1.75, 2]}
check("C17 turning both rungs together from (1,1) to (2,2) runs doughnut -> S2 x S2 (Euler number 4), not to the sphere",
      abs(diag[1]) < 1e-12 and abs(diag[2] - 4) < 1e-12, ", ".join(f"n={n}: {v:.3f}" for n, v in diag.items()))
RES["two_rungs"] = {"known": {f"{a},{b}": v for (a, b), (_, v) in known.items()}, "sphere_hit_n1": n_hit, "diag": diag}

RES["pass"] = f"{sum(PASS)}/{len(PASS)}"
log(f"\n{sum(PASS)} / {len(PASS)} pass")
json.dump(RES, open(os.path.join(HERE, "results.json"), "w"), indent=1)
open(os.path.join(HERE, "checks_output.txt"), "w").write("\n".join(OUT) + "\n")
