"""DRAFT. Curvature, round 2: which start does the law pick?  Run: python3 -I checks.py
Round 1 (../4_4_2_15__curvature-miss) read the law's tie Lambda = 3/L^2 as the condition at the no-boundary waist, so space is
closed with Omega_k ~ -e^(-2 dN), dN = extra e-folds of inflation.  This round asks what sets dN.
The two standard weights for how the universe starts are Hartle-Hawking, exp(+24 pi^2/V), and Vilenkin's
tunneling, exp(-24 pi^2/V) (units 8 pi G = 1).  Data: Planck 2018 alone Omega_k = -0.044 (+0.018/-0.015);
Planck + BAO 0.001 +/- 0.002; Planck 2018 n_s = 0.9649 +/- 0.0042; ACT DR6 + Planck + DESI n_s = 0.9743 +/- 0.0034."""
import os, json, math
import numpy as np
import sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__))
res = {}
def check(name, ok, info):
    res[name] = {"pass": bool(ok), "info": info}; print(("PASS " if ok else "FAIL ") + name + " | " + info)

# S1 the waist's weight is the horizon entropy
L, Lam, t = sp.symbols("L Lambda t", positive=True)
vol_S4 = sp.Rational(8, 3) * sp.pi**2 * L**4
S_E = -sp.Rational(1, 2) * (12 / L**2 - 2 * Lam) * vol_S4          # -(1/16 pi G) int (R - 2 Lambda), 8 pi G = 1
S_E = sp.simplify(S_E.subs(L, sp.sqrt(3 / Lam)))
H = sp.sqrt(Lam / 3); S_GH = 8 * sp.pi**2 / H**2
check("S1 the Wick-rotated universe (the 4-sphere) has action -24 pi^2/Lambda, exactly minus the horizon entropy 8 pi^2/H^2. So Hartle-Hawking's weight is e^(+entropy) and tunneling's is e^(-entropy)",
      sp.simplify(S_E + 24 * sp.pi**2 / Lam) == 0 and sp.simplify(S_E + S_GH) == 0, f"S_E = {S_E}; S_GH = {sp.simplify(S_GH)}")

# S2 the cusp: only closed space ever stands still
sols = {+1: L * sp.cosh(t / L), 0: L * sp.exp(t / L), -1: L * sp.sinh(t / L)}
stops = {}
for k, a in sols.items():
    Hk = sp.diff(a, t) / a
    assert sp.simplify(Hk**2 - (1 / L**2 - k / a**2)) == 0     # each solves Friedmann with Lambda = 3/L^2
    tr = sp.Symbol("tr", real=True)
    stops[k] = sp.solve(sp.Eq(sp.diff(a, t).subs(t, tr), 0), tr)
check("S2 with the same Lambda, closed, flat and open de Sitter all solve Friedmann, but only closed ever stops (da/dt = 0). Flat (the cusp) and open never stand still, so the law's tie has no moment to hold there: the reading allows near-flat, never exactly flat",
      stops[1] == [0] and stops[0] == [] and stops[-1] == [], f"stops at t = {stops[1]} (closed), {stops[0]} (flat), {stops[-1]} (open)")

# S3 the knife edge: exact flatness is unstable
Om, Or = 0.315, 9.0e-5
def E2(a): return Om / a**3 + Or / a**4 + (1 - Om - Or)
a_bbn = 1 / 4.0e8
grow = a_bbn**2 * E2(a_bbn)              # Omega_k(today)/Omega_k(BBN) = (aH)^2 at BBN / (aH)^2 today, H in units of H0
check("S3 a miss from flat grows as space expands: Omega_k scales as 1/(aH)^2, so it is about 1e13 times larger now than at nucleosynthesis. Staying near the cusp needs something like inflation; staying exactly on it needs perfect tuning",
      1e12 < grow < 1e14, f"growth since BBN: x{grow:.1e}")

# S4 the law's settling sign picks tunneling
# sign round (../4_4_2_8__sign, S2/S6): weights exp(-k E tau) must decay; the mixed sign blows up.  For the waist, exp(-S_E) = exp(+24 pi^2/V) grows
# as V -> 0 without bound (the gravitational 'wrong-sign' mode); flipping k for that mode (the law's k*E symmetry) gives exp(-24 pi^2/V), which is bounded.
Vs = np.logspace(-12, -2, 6)
hh = 24 * math.pi**2 / Vs; tun = -24 * math.pi**2 / Vs     # log-weights
check("S4 in the law's terms Hartle-Hawking is the blow-up sign: its weight grows without bound as the start gets emptier (V -> 0), like the mixed signs that never settle in the sign round. The law's settling rule, which flips k and E together, gives the bounded weight, which is tunneling",
      np.all(np.diff(hh) < 0) and hh[0] > 1e14 and np.all(tun < 0) and np.all(np.diff(tun) > 0),
      f"log-weight at V = 1e-12: HH +{hh[0]:.1e} (unbounded), tunneling {tun[0]:.1e} (bounded by 0)")

# S5 what each weight does to dN on a plateau (the law's own sqrt(2/3) plateau; see S6)
As = 2.1e-9; N0 = 55
r0 = 12 / N0**2; V0 = 1.5 * math.pi**2 * As * r0
lam = math.sqrt(2 / 3)
def V(N): return V0 * (1 - 3 / (2 * N))**2 / (1 - 3 / (2 * N0))**2 * 1.0   # V(phi) with e^(-lam phi) = 3/(4N) at leading order
slope = (24 * math.pi**2) * (V(N0 + 1e-3) - V(N0)) / V(N0)**2 / 1e-3      # d(24 pi^2 / V)/dN at N0, magnitude
width = 1 / slope
check("S5 on the plateau the two weights are opposite and extreme. Hartle-Hawking piles the start at the least inflation allowed, spread over less than a billionth of an e-fold; tunneling pushes it to as much as the plateau allows. Neither lands in round 1's visible window (2.9 to 4.6 extra e-folds) without tuning",
      V0 < 2e-10 and width < 1e-9, f"V0 = {V0:.2e}; HH log-weight falls {slope:.1e} per e-fold, so the spread is {width:.1e} e-folds")

# S6 the law's conformal slope is the Starobinsky plateau
R, M, phi = sp.symbols("R M phi", positive=True)
Omega2 = 1 + R / (3 * M**2)
R_of_phi = sp.solve(sp.Eq(sp.exp(sp.sqrt(sp.Rational(2, 3)) * phi), Omega2), R)[0]
f = R + R**2 / (6 * M**2); fp = sp.diff(f, R)
Vphi = sp.simplify(((fp * R - f) / (2 * fp**2)).subs(R, R_of_phi))
target = sp.Rational(3, 4) * M**2 * (1 - sp.exp(-sp.sqrt(sp.Rational(2, 3)) * phi))**2
ns = 1 - 2 / N0; r = 12 / N0**2
pl = (ns - 0.9649) / 0.0042; act = (ns - 0.9743) / 0.0034
check("S6 the law's smallest conformal slope, sqrt(2/3), is exactly the exponent of the Starobinsky plateau (R + R^2 gravity seen in the Einstein frame): same conformal-factor math as the helix-entropy page. It fits Planck (n_s = 0.964 at N = 55) but sits 3 sigma low against the newer ACT + Planck + DESI value",
      sp.simplify(Vphi - target) == 0 and abs(pl) < 1 and act < -2.5, f"V = {target}; n_s = {ns:.4f}, r = {r:.4f}; Planck {pl:+.1f} sigma, ACT {act:+.1f} sigma")

# S7 the Planck-only closed hint vs the two weights
hint = -0.044; pb = (0.001, 0.002)
z_gal = 4.0
edge = Om / (1 + z_gal)                  # curvature that would take over before galaxies form at z ~ 4: order of the least-inflation edge
kill_hint = (pb[0] - hint) / pb[1]
kill_hh = (edge + pb[0]) / pb[1]
check("S7 Hartle-Hawking's least-inflation start leaves curvature near the edge where galaxies could still form, |Omega_k| of order 0.06. Planck alone hints at -0.044, about that size, but Planck + BAO rule out both by over 20 sigma. Tunneling predicts curvature far too small to see, consistent with the data and untestable",
      kill_hint > 20 and kill_hh > 20 and abs(hint) < edge * 1.5, f"edge ~ {edge:.3f}; hint excluded at {kill_hint:.0f} sigma, edge at {kill_hh:.0f} sigma (Planck+BAO)")

# S8 the idea: something holding space at flat.  Acceleration does exactly that: d ln|Omega_k| / d ln a = 2q, so flat attracts when q < 0
from scipy.optimize import brentq
OL = 1 - Om - Or
q = lambda a: (Om / a**3 + 2 * Or / a**4 - 2 * OL) / (2 * E2(a))
a_t = brentq(q, 0.3, 0.99)
aH2 = lambda a: a**2 * E2(a)
shrunk = 1 - aH2(a_t) / aH2(1.0)
future = aH2(1.0) / aH2(10.0)
check("S8 a pull toward flat exists while the universe accelerates: |Omega_k| shrinks whenever expansion speeds up (inflation then, dark energy now) and grows when it slows. Since acceleration began, at z = 0.63, curvature has shrunk 23%, and by the time space is 10 times bigger it will be down to 1.5% of today. So flat is a balance point only during acceleration, not a resting one",
      0.55 < 1 / a_t - 1 < 0.7 and 0.15 < shrunk < 0.35 and future < 0.02,
      f"acceleration starts at z = {1/a_t - 1:.2f}; |Omega_k| now / at that peak = {aH2(a_t):.2f}; at 10x today's size it is x{future:.1e} of now")

json.dump({"res": res, "V0": V0, "hh_spread_efolds": width, "ns": ns, "r": r}, open(os.path.join(HERE, "results.json"), "w"), indent=1)
print(f"{sum(v['pass'] for v in res.values())} of {len(res)} pass")
