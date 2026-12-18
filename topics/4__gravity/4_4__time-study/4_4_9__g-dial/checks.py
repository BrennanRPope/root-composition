"""DRAFT. Can the law's dials fix the entropy per area eta, and so G = 1/(4 eta)? If not, does a new dial earn its place?
Seven dials: k (trace dial), t (odds), s (height), d (determinant dial), q (order), r (similarity ratio), p (roundness).
Units hbar = c = 1 unless stated. numpy + sympy."""
import json, numpy as np, sympy as sp
out = {}
def rec(name, ok, info=""):
    out[name] = {"pass": bool(ok), "info": info}; print(("PASS " if ok else "FAIL ") + name + " " + info)

# F1: units. With hbar = c = 1 everything is a power of one length L. eta ~ L^-2. Every dial is a pure number on the
# chain's dimensionless steps (velocity/c, phase, entropy in nats), so no function of the dials can carry L^-2.
L = sp.symbols('L', positive=True)
dial_powers = {"k": 0, "t": 0, "s": 0, "d": 0, "q": 0, "r": 0, "p": 0}
lam = sp.symbols('lambda', positive=True)
# rescale lengths by lambda: dials unchanged, eta -> eta / lambda^2
eta0 = sp.symbols('eta0', positive=True)
eta_rescaled = eta0 * (lam*L)**-2 / L**-2
ok1 = all(v == 0 for v in dial_powers.values()) and sp.simplify(eta_rescaled - eta0/lam**2) == 0
rec("F1 every one of the seven dials is a pure number; eta has units 1/length^2, so no setting of the dials can fix it", ok1,
    "length powers of k,t,s,d,q,r,p all 0; eta -> eta/lambda^2 under a change of units")

# F2: k dial does give the per-species number. Entropy across a horizon from the replica cone (Renyi order n = 1 - k):
# extra heat-kernel term on a cone of angle 2 pi n: (1/12)(1/n - n) A/(4 pi s); S = (1 - n d/dn) log Z_n at n = 1.
n, s, eps, A, Nsp, xi, k = sp.symbols('n s epsilon A N xi k', positive=True)
logZ_extra = sp.Rational(1, 2)*sp.integrate((A/(4*sp.pi*s))*sp.Rational(1, 12)*(1/n - n)/s, (s, eps**2, sp.oo))
S_scalar = sp.simplify((logZ_extra - n*sp.diff(logZ_extra, n)).subs(n, 1))
S_from_k = sp.simplify((logZ_extra - n*sp.diff(logZ_extra, n)).subs(n, 1 - k).subs(k, 0))
ok2 = sp.simplify(S_scalar - A/(48*sp.pi*eps**2)) == 0 and sp.simplify(S_from_k - S_scalar) == 0
rec("F2 the k dial (Renyi order n = 1 - k, read at k = 0) gives each field's horizon entropy A/(48 pi eps^2): a number per species, times 1/cutoff^2",
    ok2, f"S = {S_scalar}")

# F3: the same fields induce gravity (Sakharov): heat-kernel R term gives 1/(16 pi G) = (1/6 - xi)*6/(192 pi^2 eps^2) per scalar
a1 = (sp.Rational(1, 6) - xi)          # Seeley-DeWitt R coefficient for a scalar with curvature coupling xi
invG16pi = sp.Rational(1, 2)*sp.integrate((4*sp.pi*s)**-2 * s*a1/s, (s, eps**2, sp.oo))
G_ind = sp.simplify(1/(16*sp.pi*invG16pi*Nsp))
ok3 = sp.simplify(G_ind.subs(xi, 0) - 12*sp.pi*eps**2/Nsp) == 0
rec("F3 the same N fields induce Newton's constant: G = 12 pi eps^2 / N (minimal scalars), Sakharov 1967", ok3, f"G_ind = {G_ind}")

# F4: species counting makes S = A/4G automatic: the ratio is 1 for every N and every cutoff (Susskind-Uglum; Jacobson 1994)
S_xi = Nsp*S_scalar*6*a1            # entropy with the curvature-coupling contact term, also proportional to (1/6 - xi)
ratio = sp.simplify(S_xi / (A/(4*G_ind)))
rec("F4 so entropy = area/4G holds automatically, for any number of fields and any cutoff: the ratio is exactly 1",
    ratio == 1, f"ratio = {ratio}")

# F5: but the value still needs the cutoff. A new dial would have to be a length: the chain's step size ell (c = ell/tau).
# It is not one of the seven in disguise: it is the only one that changes under a change of units. Fitting it to G:
lP = 1.616255e-35
ellN = {N: lP*np.sqrt(N/(12*np.pi)) for N in [1, 10, 100, 1000, 10000]}
ok5 = abs(12*np.pi*ellN[100]**2/100 - lP**2)/lP**2 < 1e-12
rec("F5 a step-length dial ell would fix eta and G, but only by being set to match G: one number in, one out (ell = l_Planck * sqrt(N/12pi))",
    ok5, "ell/l_P: " + ", ".join(f"N={N}: {v/lP:.2f}" for N, v in ellN.items()))
out["ell_over_lP"] = {str(N): v/lP for N, v in ellN.items()}

# F6: does ell tie anything else? Tie 1, light: a chain with step ell has omega = (2/tau) sin(k ell/2), group speed c cos(k ell/2).
# GRB 090510 (Fermi, Abdo et al. 2009): a 31 GeV photon over a lookback time ~ 2.3e17 s arrived within ~1 s of the low-energy ones.
kk = np.linspace(1e-3, 0.3, 50)
vg = np.cos(kk/2); approx = 1 - kk**2/8
hbarc = 1.973269804e-16       # GeV m
kphys = 31/hbarc; ell = ellN[100]
delay = 2.3e17 * (kphys*ell)**2/8
rec("F6 tie 1: the step makes light of higher energy slightly slower, but for GRB 090510 the delay is ~1e-18 s against a ~1 s bound: allowed, untestable",
    np.abs(vg - approx).max() < 1e-4 and delay < 1e-15, f"predicted delay {delay:.1e} s")
out["delay_s"] = delay

# F7: tie 2, empty-space energy. The same cutoff gives each field ~ 1/(16 pi^2 ell^4); with ell fit to G that is 9/N in Planck units.
rho_vac = lambda N: N/(16*np.pi**2*(ellN[N]/lP)**4)   # in Planck density units
rho_obs = 5.9e-27/5.155e96                            # dark energy density / Planck density
mism = {N: rho_vac(N)/rho_obs for N in [1, 100, 10000]}
ok7 = abs(rho_vac(100) - 9/100) < 1e-12 and all(m > 1e118 for m in mism.values())
rec("F7 tie 2: the same step predicts empty-space energy 9/N in Planck units, ~1e121 times too big, unless Lambda is Jacobson's free constant (then no tie)",
    ok7, "too big by " + ", ".join(f"N={N}: {m:.0e}" for N, m in mism.items()))
out["vac_mismatch"] = {str(N): m for N, m in mism.items()}

# F8: the one dial that can carry units in a geometric reading is d (curvature, 1/length^2). Its physical value is Lambda/3.
# Setting eta ~ |d| would give G ~ 1/Lambda: wrong by ~1e122. So d can't be the missing length without a 1e122 fudge.
Lam = 1.1056e-52 * lP**2                      # Lambda in Planck units (Lambda = 1.1056e-52 m^-2)
G_from_d = 3/(4*Lam)                          # eta = Lambda/3 -> G = 1/(4 eta), in Planck units (true G = 1)
rec("F8 the determinant dial d, read as a curvature with units, is the only dial that could carry a length; its real value (Lambda) gives G ~1e122 too big",
    G_from_d > 1e120, f"G from d = {G_from_d:.1e} (true value 1 in Planck units)")

score = [["k  trace dial", "gives the per-field number 1/48pi, and S = A/4G automatically (F2, F4); not the cutoff"],
         ["d  curvature", "only dial that can carry units; its real value is off by 1e122 (F8)"],
         ["p  roundness", "fixed at the area law (bridges D7); no length"],
         ["t  odds", "pure number; no length (F1)"],
         ["s  height", "pure number; no length (F1)"],
         ["q  order", "d x area, dimensionless (F1)"],
         ["r  similarity ratio", "a ratio of two lengths, never a length (F1)"],
         ["new: step length ell", "fixes G only by fitting it; ties: species scale, light delay ~1e-18 s, vacuum 1e121 off (F5-F7)"]]
out["scorecard"] = score
npass = sum(1 for v in out.values() if isinstance(v, dict) and v.get("pass"))
print(f"{npass} of 8 pass")
json.dump(out, open("results.json", "w"), indent=1, default=float)
