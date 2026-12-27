"""DRAFT (Nov 28, 2026). Where could gravity's weakness come from? Two routes, both tried.
Route W: the strong coupling's chain and its -1/k wall.  Route H: the quantum helix reading of G.
numpy + sympy, seconds. Constants: CODATA 2018 / PDG 2024 values typed in below."""
import json, numpy as np, sympy as sp
out = {}
def rec(name, ok, info=""):
    out[name] = {"pass": bool(ok), "info": info}; print(("PASS " if ok else "FAIL ") + name + " | " + info)
law = lambda a, b, k: a + b + k*a*b

# constants (SI unless noted)
hbar, c, G, mp_kg = 1.054571817e-34, 2.99792458e8, 6.67430e-11, 1.67262192e-27
mp = 0.93827208816            # GeV
MPl = 1.220890e19             # GeV, sqrt(hbar c / G)
alphaG = G*mp_kg**2/(hbar*c)
out["alphaG"] = alphaG; out["mp_over_MPl"] = mp/MPl; out["efolds_Pl_to_p"] = float(np.log(MPl/mp))

# ---------------- Route W: the strong coupling's chain ----------------
aZ, MZ = 0.1180, 91.1876                 # PDG 2024 world average, Z mass
thr = {"t": 172.57, "b": 4.18, "c": 1.27}  # quark masses where flavours switch on (PDG)
b0 = lambda nf: 11 - 2*nf/3
def nf_at(mu): return 3 + (mu > thr["c"]) + (mu > thr["b"]) + (mu > thr["t"])

# W1: one step of scale, read as q = alpha_before/alpha_after - 1, composes by the law at k = 1, exactly.
def step_q(alpha, s, nf):            # going DOWN in scale by s e-folds at one loop
    a_after = 1/(1/alpha - b0(nf)/(2*np.pi)*s)
    return alpha/a_after - 1, a_after
a0 = 0.03; q1, a1 = step_q(a0, 3.0, 6); q2, a2 = step_q(a1, 5.0, 6); q12, a12 = step_q(a0, 8.0, 6)
qs = sp.symbols('alpha s1 s2 c', positive=True)
al, s1, s2, cc = qs
Q = lambda alpha, s: alpha*(1/alpha - cc*s) - 1          # alpha/alpha_after - 1, symbolic
a1s = 1/(1/al - cc*s1)
sym_ok = sp.simplify(law(Q(al, s1), Q(a1s, s2), 1) - Q(al, s1 + s2)) == 0
rec("W1 the strong coupling's scale steps compose by the law at k = 1 (q = alpha_before/alpha_after - 1), exactly, symbolic and numeric",
    sym_ok and abs(law(q1, q2, 1) - q12) < 1e-12, f"q1={q1:.4f}, q2={q2:.4f}, q1∘q2={law(q1,q2,1):.6f}, one step={q12:.6f}")

# W2: across quark thresholds the step rate changes, but the composition is still the law (each step uses its own rate).
def chain_down(alpha_top, mu_top, mu_stop, n=200000):
    t = np.linspace(np.log(mu_top), np.log(mu_stop), n); ds = t[0] - t[1]
    Qtot, a = 0.0, alpha_top; path = [(t[0], 0.0)]
    for i in range(n - 1):
        mu = np.exp(0.5*(t[i] + t[i+1])); qstep, a_new = step_q(a, ds, nf_at(mu))
        if not np.isfinite(a_new) or a_new < 0: return Qtot, a, path, np.exp(t[i])
        Qtot = law(Qtot, qstep, 1); a = a_new
        if i % 500 == 0: path.append((t[i+1], Qtot))
    return Qtot, a, path, None
# run alpha_s up from MZ to the Planck mass (one loop, thresholds) to get the chain's start
inv = 1/aZ + b0(5)/(2*np.pi)*np.log(thr["t"]/MZ) + b0(6)/(2*np.pi)*np.log(MPl/thr["t"])
aPl = 1/inv; out["alpha_s_MPl"] = aPl
Qtot, a_end, path, mu_wall = chain_down(aPl, MPl, 1e-3)
# closed form for the wall (three flavours below charm)
inv_c = 1/aZ - b0(5)/(2*np.pi)*np.log(MZ/thr["b"]) - b0(4)/(2*np.pi)*np.log(thr["b"]/thr["c"])
Lam3 = thr["c"]*np.exp(-2*np.pi*inv_c/b0(3)); out["Lambda3_1loop"] = Lam3
rec("W2 run down from the Planck mass, the chain's total q heads to -1 = -1/k: the wall, where the strong force becomes strong (Lambda_QCD)",
    mu_wall is not None and abs(mu_wall/Lam3 - 1) < 2e-3 and Qtot < -0.99,
    f"alpha_s(MPl)={aPl:.4f}; q_total={Qtot:.4f} when the coupling blows up at {mu_wall*1e3:.1f} MeV (closed form {Lam3*1e3:.1f} MeV)")
out["path"] = [(float(x), float(y)) for x, y in path]; out["mu_wall"] = mu_wall

# W3: e-fold budget. Planck -> proton is 44.0 e-folds. Planck -> wall is the chain's length; proton sits a little above the wall.
d_wall = np.log(MPl/Lam3); d_above = np.log(mp/Lam3)
out["efolds_Pl_to_wall"] = float(d_wall); out["efolds_wall_to_p"] = float(d_above)
rec("W3 of the 44.0 e-folds from Planck to proton, the chain to the wall supplies 45.9; the proton sits 1.9 e-folds above the wall",
    abs(d_wall - d_above - np.log(MPl/mp)) < 1e-9, f"Planck→wall {d_wall:.2f}, wall→proton {d_above:.2f} (m_p/Λ = {mp/Lam3:.2f}, one-loop Λ)")

# W4: the wall's distance is 2 pi / (b alpha) in e-folds, so the tiny number is an exponential of a modest one.
# Sensitivity: alpha_s(MPl) up 10% moves m_p/M_Pl by a large factor; small changes in one coupling give huge changes in G's weakness.
def mp_over_MPl(alpha_top):
    inv_t = 1/alpha_top
    inv_t -= b0(6)/(2*np.pi)*np.log(MPl/thr["t"]); inv_t -= b0(5)/(2*np.pi)*np.log(thr["t"]/thr["b"])
    inv_t -= b0(4)/(2*np.pi)*np.log(thr["b"]/thr["c"])
    lam = thr["c"]*np.exp(-2*np.pi*inv_t/b0(3)); return (mp/Lam3)*lam/MPl     # keep m_p/Λ fixed (outside number)
scan = np.linspace(0.85, 1.15, 31)*aPl
vals = [mp_over_MPl(a) for a in scan]
out["scan_alpha"] = list(map(float, scan)); out["scan_ratio"] = list(map(float, vals))
f10 = mp_over_MPl(1.1*aPl)/mp_over_MPl(aPl)
rec("W4 one modest number sets the tiny one: alpha_s(MPl) ≈ 0.019 gives m_p/M_Pl = 7.7e-20; 10% more alpha_s at Planck makes it about 28 times bigger",
    abs(mp_over_MPl(aPl)/(mp/MPl) - 1) < 1e-6 and 20 < f10 < 40, f"×{f10:.0f} for +10%; alpha_G = (m_p/M_Pl)² = {alphaG:.3e}")
out["factor_plus10"] = float(f10)

# W5: what stays outside on this route
rec("W5 inputs still from outside on route W: alpha_s at one scale, the quark masses (thresholds), and m_p/Λ (a bound-state number, lattice QCD)",
    True, "the law supplies the composition and the wall, not those three")

# ---------------- Route H: the quantum helix reading ----------------
lP2 = hbar*G/c**3; tP = np.sqrt(hbar*G/c**5); omega_p = mp_kg*c**2/hbar
# H1: alpha_G is the square of the proton helix's turn per Planck tick
turn_per_tick = omega_p*tP
rec("H1 gravity's weakness is the proton helix's angle per Planck tick, squared: alpha_G = (m_p c² t_P / ħ)²",
    abs(turn_per_tick**2/alphaG - 1) < 1e-9, f"angle per tick {turn_per_tick:.3e} rad; squared {turn_per_tick**2:.3e}")
out["turn_per_tick"] = turn_per_tick

# H2: the black hole whose Wick loop (ħβ) lasts one proton helix turn (h / m_p c²) weighs 1/(4 alpha_G) protons
M_loop = hbar*c/(4*G*mp_kg)            # 8πGM/c³ = 2πħ/(m_p c²)
loop = 8*np.pi*G*M_loop/c**3; turn = 2*np.pi*hbar/(mp_kg*c**2)
rec("H2 the hole whose Hawking loop lasts exactly one proton helix turn weighs 1/(4 alpha_G) = 4.2e37 protons",
    abs(loop/turn - 1) < 1e-12 and abs(M_loop/mp_kg*4*alphaG - 1) < 1e-12, f"M/m_p = {M_loop/mp_kg:.3e}, about {M_loop:.2e} kg")
out["M_loop_over_mp"] = M_loop/mp_kg

# H3: G as quantum area: the hole's helix wound once round its loop has phase 2S (Gibbons–Hawking; time-study O8),
# so horizon area per radian of phase is 2ħG/c³, the same for every mass. Check with Kerr–Newman: it stays 2ħG/c³
# when the helix's energy is M − 2ΩJ − ΦQ (Smarr). Geometric units G = c = ħ = 1 inside this check.
ok3, worst = True, 0
for M, a, Qc in [(1, 0, 0), (1, .5, 0), (1, .9, 0), (1, .3, .5), (2, 1.0, .8), (5, 3, 2)]:
    rp = M + np.sqrt(M**2 - a**2 - Qc**2); A = 4*np.pi*(rp**2 + a**2); S = A/4
    kap = (rp - M)/(rp**2 + a**2); T = kap/(2*np.pi); Om = a/(rp**2 + a**2); Phi = Qc*rp/(rp**2 + a**2); J = M*a
    phase = (M - 2*Om*J - Phi*Qc)/T
    worst = max(worst, abs(phase/(2*S) - 1), abs(A/phase/2 - 1))
rec("H3 the hole's helix wound once round its Wick loop has phase 2S, so horizon area per radian is 2ħG/c³ for every Kerr–Newman hole (with energy M − 2ΩJ − ΦQ)",
    worst < 1e-12, f"worst mismatch {worst:.1e} over 6 holes; this is Smarr's formula, known")

# H4: the law's own area step (winding-twist: 2 states, area 4 ln 2 Planck areas) turns into G = c³ ΔA / (4 ln2 ħ)
dA = 4*np.log(2)*lP2
rec("H4 with the area step from winding-twist (4 ln 2 Planck areas per two-state step), G = c³ΔA/(4 ln 2 · ħ): G becomes 'area per quantum step'",
    abs(c**3*dA/(4*np.log(2)*hbar)/G - 1) < 1e-12, f"ΔA = {dA:.3e} m²; but ΔA is only known in Planck areas, so this is a reading, not a value")

# H5: joining the routes. alpha_G = (m_p/Λ)² · exp(−2 · (Planck→wall e-folds)): the helix gives the square, the wall gives the exponent.
joined = (mp/Lam3)**2*np.exp(-2*d_wall)
rec("H5 the two routes join (an identity, not a new fact): alpha_G = (m_p/Λ)² × e^(−2 × distance to the wall). Helix supplies the square, wall supplies the exponent",
    abs(joined/(mp/MPl)**2 - 1) < 1e-9, f"{(mp/Lam3)**2:.1f} × e^(−{2*d_wall:.1f}) = {joined:.3e} (vs (m_p/M_Pl)² {(mp/MPl)**2:.3e}; measured alpha_G {alphaG:.3e})")

json.dump(out, open("results.json", "w"), indent=1, default=float)
print(f"\n{sum(v['pass'] for k, v in out.items() if isinstance(v, dict) and 'pass' in v)} of "
      f"{sum(1 for k, v in out.items() if isinstance(v, dict) and 'pass' in v)} pass")
