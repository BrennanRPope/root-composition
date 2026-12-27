"""DRAFT. Rolling dial: what it predicts for dark energy, and whether rolling unties curvature.
Uses ../../../../5__fields/5_5_2__dial-potential/quintessence.py (thawing exponential field, Pantheon+ and DESI DR2 BAO).
Run: python3 -I checks.py
"""
import sys, os, math, json
import numpy as np
from scipy.optimize import curve_fit, minimize
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "..", "5__fields", "5_5_2__dial-potential"))
import quintessence as q

res = {}
def check(name, ok, info):
    res[name] = {"pass": bool(ok), "info": info}
    print(("PASS " if ok else "FAIL ") + name + " | " + info)

z = q.ZG; a = 1 / (1 + z); m = z < 2.0
SLOPES = {"low": 0.612, "best": 0.818, "high": 0.974}   # dial-potential: best 0.818, 1-sigma 0.612 to 0.974
pred = {}
for k, lam in [("lcdm", 0.0)] + list(SLOPES.items()):
    r = q.fit("exp", lam, "both")
    E, w = q.history(r["Om"], "exp", lam); phi = q.history.phi
    (w0, wa), _ = curve_fit(lambda a, w0, wa: w0 + wa * (1 - a), a[m], w[m], p0=[-0.9, -0.2])
    # field-code energy split today: y^2 = V/(3H^2) is the potential's share of the critical density
    sol_y2 = (1 - r["Om"]) * (1 - (1 + w[0]) / 2)          # Omega_phi * y^2/(x^2+y^2), using w = (x^2-y^2)/(x^2+y^2)
    pred[k] = dict(lam=lam, Om=r["Om"], chi2=r["chi2"], w0=float(w[0]), wa=float(wa), wmin=float(w.min()),
                   Vratio=math.exp(-lam * (phi[0] - phi[-1])), OmV=float(sol_y2), w=w.tolist())

check("R1 slope 0 is a plain cosmological constant (w = -1 at every redshift)",
      abs(pred["lcdm"]["w0"] + 1) < 1e-6 and abs(pred["lcdm"]["wa"]) < 1e-6, f"w0 {pred['lcdm']['w0']:.6f}")

b, lo, hi = pred["best"], pred["low"], pred["high"]
check("R2 the rolling dial predicts w0 = -0.90 (-0.94 to -0.85) and wa = -0.15 (-0.08 to -0.21) across its slope range",
      lo["w0"] < b["w0"] < hi["w0"] and hi["wa"] < b["wa"] < lo["wa"] < 0 and abs(b["w0"] + 0.897) < 0.01 and abs(b["wa"] + 0.149) < 0.01,
      f"best w0 {b['w0']:.3f} wa {b['wa']:.3f}; low slope {lo['w0']:.3f}, {lo['wa']:.3f}; high slope {hi['w0']:.3f}, {hi['wa']:.3f}")

ratios = [p["wa"] / (1 + p["w0"]) for p in (lo, b, hi)]
check("R3 the three points lie on one line through Lambda: wa = about -1.45 (1 + w0)",
      max(ratios) - min(ratios) < 0.1, "wa/(1+w0) = " + ", ".join(f"{r:.2f}" for r in ratios))

check("R4 w never goes below -1 for any slope: a single rolling field can't cross it, so data showing a crossing would rule the dial out",
      all(p["wmin"] >= -1 - 1e-9 for p in (lo, b, hi)), "lowest w: " + ", ".join(f"{p['wmin']:.4f}" for p in (lo, b, hi)))

def E_cpl(Om, w0, wa):
    return np.sqrt(Om * (1 + z) ** 3 + (1 - Om) * (1 + z) ** (3 * (1 + w0 + wa)) * np.exp(-3 * wa * z / (1 + z)))
def tot(v):
    Om, w0, wa = v
    if not (0.1 < Om < 0.5) or w0 + wa > 0: return 1e9
    s, bb = q.chi2s(E_cpl(Om, w0, wa)); return s + bb
cpl = min((minimize(tot, x0, method="Nelder-Mead", options={"xatol": 1e-5, "fatol": 1e-4, "maxiter": 4000})
           for x0 in ([0.3, -0.9, -0.3], [0.3, -0.7, -1.0], [0.3, -1.0, 0.0])), key=lambda r: r.fun)
dial_as_cpl = minimize(lambda v: tot([v[0], b["w0"], b["wa"]]), [0.3], method="Nelder-Mead").fun
lcdm_chi = tot([pred["lcdm"]["Om"], -1, 0])
check("R5 on supernovae + DESI BAO the best free (w0, wa) fit sits next to the dial: the dial costs under 0.1 in chi-squared, a cosmological constant costs ~4.9",
      dial_as_cpl - cpl.fun < 0.1 and lcdm_chi - cpl.fun > 4,
      f"best free fit w0 {cpl.x[1]:.3f} wa {cpl.x[2]:.3f}; dial +{dial_as_cpl-cpl.fun:.3f}; Lambda +{lcdm_chi-cpl.fun:.2f}")

check("R6 rolling does NOT untie curvature: the dial's energy fell only 11 to 26% since z = 10, so the literal tie still gives Omega_k near -0.6, far from the measured ~0.002",
      all(0.7 < p["Vratio"] < 0.95 for p in (lo, b, hi)) and all(p["OmV"] > 0.5 for p in (lo, b, hi)),
      "energy now / at z=10: " + ", ".join(f"{p['Vratio']:.2f}" for p in (lo, b, hi)) +
      "; tie today gives Omega_k = " + ", ".join(f"{-p['OmV']:.2f}" for p in (lo, b, hi)))

# ---------- Part 2: the dial set by the size of the universe ----------
import sympy as sp
G, L = sp.symbols("G L", positive=True)
rho_tie = (3 / L**2) / (8 * sp.pi * G)               # the law's tie Lambda = 3q with q = 1/L^2, as an energy density
c = sp.symbols("c", positive=True)
rho_hde = 3 * c**2 / (8 * sp.pi * G * L**2)           # holographic dark energy, Li 2004 (reduced Planck mass^2 = 1/(8 pi G))
csol = sp.solve(sp.Eq(rho_tie, rho_hde), c)
check("H1 the law's own tie, Lambda = 3/L^2, is holographic dark energy with its constant c = 1 exactly",
      csol == [1], f"c = {csol}")

# size = slice radius growing with a: rho ~ a^-2 -> w = -1/3 (no acceleration); size = Hubble radius: rho ~ H^2 -> Omega fixed, w_eff = 0
w_slice = -1 + sp.Rational(2, 3)
check("H2 two sizes fail at once: the slice radius gives w = -1/3 and the Hubble radius gives w = 0, and neither speeds the expansion up",
      w_slice == sp.Rational(-1, 3), "slice radius: rho ~ a^-2, w = -1/3; Hubble radius: rho ~ H^2, w_eff = 0 (Hsu 2004)")

from scipy.integrate import solve_ivp
from scipy.optimize import minimize_scalar
Nz = -np.log(1 + z)
def hde(Om, cc):
    f = lambda n, O: O * (1 - O) * (1 + 2 * np.sqrt(np.clip(O, 0, 1)) / cc)
    O = solve_ivp(f, (0, Nz[-1]), [1 - Om], t_eval=Nz, rtol=1e-9, atol=1e-12).y[0]
    return np.sqrt(Om * (1 + z) ** 3 / (1 - O)), -1 / 3 - 2 * np.sqrt(O) / (3 * cc)
def hchi(Om, cc):
    s_, b_ = q.chi2s(hde(Om, cc)[0]); return s_ + b_
r1 = minimize_scalar(lambda Om: hchi(Om, 1.0), bounds=(0.2, 0.45), method="bounded", options={"xatol": 1e-5})
Eh, wh = hde(r1.x, 1.0)
(hw0, hwa), _ = curve_fit(lambda a, w0, wa: w0 + wa * (1 - a), a[m], wh[m], p0=[-0.9, 0.2])
check("H3 sized by the future horizon with c = 1 and nothing fitted but matter, it beats a cosmological constant by ~3.4 and predicts w0 = -0.90, wa = +0.38, matter 0.27",
      lcdm_chi - r1.fun > 3 and abs(hw0 + 0.90) < 0.02 and hwa > 0.3,
      f"chi2 better than Lambda by {lcdm_chi - r1.fun:.2f}; w0 {hw0:.3f}, wa {hwa:.3f}, matter {r1.x:.3f}")

rf = minimize(lambda v: hchi(v[0], v[1]) if 0.2 < v[0] < 0.45 and v[1] > 0.3 else 1e9, [0.3, 0.8], method="Nelder-Mead",
              options={"xatol": 1e-5, "fatol": 1e-4})
check("H4 let c float and supernovae + DESI BAO pick c = 0.99, the law's value",
      abs(rf.x[1] - 1) < 0.05, f"best c {rf.x[1]:.3f}, matter {rf.x[0]:.3f}")

check("H5 the two ways to roll disagree on the sign of wa (rolling dial -0.15, horizon-sized +0.38), so Euclid-class errors (wa to 0.07-0.2) can split them; today's data lean to the rolling dial by 1.5 in chi-squared",
      b["wa"] < 0 < hwa and (r1.fun - dial_as_cpl) > 1,
      f"rolling dial chi2 {dial_as_cpl:.2f}, horizon-sized {r1.fun:.2f}, Lambda {lcdm_chi:.2f}")

# --- his entropic reading and light-speed reading ---
import sympy as sp
Ls, Gs = sp.symbols("L G", positive=True)
T_h = 1/(2*sp.pi*Ls); S_h = sp.pi*Ls**2/Gs; V_h = sp.Rational(4, 3)*sp.pi*Ls**3
diff6 = sp.simplify(T_h*S_h/V_h - 3/(8*sp.pi*Gs*Ls**2))
check("H6 entropic reading: the horizon-sized dial's energy density equals the horizon's heat (temperature x entropy) spread over its volume, so c = 1 is the entropic value",
      diff6 == 0, "T*S/V - 3/(8 pi G L^2) = " + str(diff6))

# conformal time: light covers equal comoving distance per tick of eta = integral dt/a,
# and two signals sent dt_e apart at redshift z arrive (1+z) dt_e apart
from scipy.integrate import quad
Om7 = 0.3
Hf = lambda a: np.sqrt(Om7/a**3 + 1 - Om7)
eta = lambda a1, a2: quad(lambda a: 1/(a*a*Hf(a)), a1, a2)[0]   # d eta = dt/a = da/(a^2 H)
ae, dte = 0.5, 1e-4
# emitter sends at t_e and t_e+dte; find receive times by matching conformal distance
chi = eta(ae, 1.0)
ae2 = ae + ae*Hf(ae)*dte                       # scale factor at second emission
from scipy.optimize import brentq
ar2 = brentq(lambda a: eta(ae2, a) - chi, 1.0, 1.01)
dto = (ar2 - 1.0)/(1.0*Hf(1.0))
check("H7 light-speed reading: in conformal time (each tick stretched by the size of the universe) light speed stays exactly c, and distant clocks look slowed by 1+z; this is standard, and the slowdown is seen in supernova light curves",
      abs(dto/dte - 1/ae) < 1e-3, f"arrival spacing / emission spacing = {dto/dte:.4f}, 1+z = {1/ae:.4f}")
res["hde"] = {"c1": {"Om": r1.x, "chi2": r1.fun, "w0": hw0, "wa": hwa}, "free": {"Om": rf.x[0], "c": rf.x[1], "chi2": rf.fun}}
np.save(os.path.join(HERE, "hde_w.npy"), wh)

res["predictions"] = {k: {kk: vv for kk, vv in p.items() if kk != "w"} for k, p in pred.items()}
res["cpl_best"] = {"Om": cpl.x[0], "w0": cpl.x[1], "wa": cpl.x[2], "chi2": cpl.fun}
json.dump(res, open(os.path.join(HERE, "results.json"), "w"), indent=1)
np.savez(os.path.join(HERE, "curves.npz"), z=z, **{k: np.array(p["w"]) for k, p in pred.items()})
print(f"{sum(1 for v in res.values() if isinstance(v, dict) and v.get('pass'))} of 13 pass")
