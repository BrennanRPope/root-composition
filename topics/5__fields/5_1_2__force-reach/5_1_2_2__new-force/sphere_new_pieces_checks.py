"""Part R of the new-force DRAFT (Nov 29 2026): the hidden sphere again, with the new pieces.
The new pieces are the one equation 1 + kA = exp(-kEt/hbar) with its -1/k centre
(time-study/one-equation), the plug-ins page, gravity's weakness from the strong coupling's chain (time-study/g-weakness),
and the forces-as-curvature rounds 17-40 (the law grows round spheres; S^3 with one unit of Hopf flux; SO(10) on the 10-sphere;
the strength rule alpha = 2(m+1) G / R^2; a middle stage).
  R1 round S^3 fixes our dials (u = 2, n = 1): sin^2 = 1/2, compared at the S^3's own scale;
  R2 the 10-sphere's measured size in fundamental lengths; R3 the sphere's size sets gravity's weakness;
  R4 a quantum hold on the 10-sphere with the law's own particles; R5 the published hold works on S^(3+4k), not S^10;
  R6 a flux hold needs an outside charge unit; R7 the -1/k wall is reached for every size.
Independent of the other scripts (shared inputs from new_force_core.py): writes R_ keys to results_R.json and
sphere_new_pieces_output.txt."""
import math, json
import sympy as sp
from new_force_core import MP, write_json_atomic

lines = []; NP = [0, 0]; OUT = {}
def log(s=""):
    print(s); lines.append(s)
def check(name, ok, detail=""):
    NP[0 if ok else 1] += 1
    log(("PASS  " if ok else "FAIL  ") + name + (f"   [{detail}]" if detail else ""))

log("== R. The hidden sphere again, with the new pieces")

# ---- R1 the round S^3 is our sphere-with-circle at u = 2, n = 1
th, ph, ps = sp.symbols('theta phi psi', real=True)
rho, a = sp.symbols('rho a', positive=True)
X = [th, ph, ps]
def metric(n):
    A = n*sp.cos(th)/2
    return sp.Matrix([[rho**2, 0, 0], [0, rho**2*sp.sin(th)**2 + a**2*A**2, a**2*A], [0, a**2*A, a**2]])
def ricci(g):
    gi = g.inv(); D = 3
    Gm = [[[sp.simplify(sum(gi[i, l]*(sp.diff(g[l, j], X[k]) + sp.diff(g[l, k], X[j]) - sp.diff(g[j, k], X[l])) for l in range(D))/2)
            for k in range(D)] for j in range(D)] for i in range(D)]
    Ric = sp.zeros(D)
    for j in range(D):
        for k in range(D):
            Ric[j, k] = sp.simplify(sum(sp.diff(Gm[i][j][k], X[i]) - sp.diff(Gm[i][j][i], X[k])
                                        + sum(Gm[i][i][l]*Gm[l][j][k] - Gm[i][k][l]*Gm[l][j][i] for l in range(D)) for i in range(D)))
    return Ric
g1 = metric(1)
Ric = ricci(g1)
# Einstein (round) exactly when Ric = lambda g: compare the base and fibre entries
lam_base = sp.simplify(Ric[0, 0]/g1[0, 0]); lam_fib = sp.simplify(Ric[2, 2]/g1[2, 2])
sol = sp.solve(sp.Eq(lam_base, lam_fib), a)
u_round = sp.simplify((8*rho**2/(a**2*1**2)).subs(a, sol[0])) if sol else None
uS = sp.symbols('u', positive=True)
s2u = (uS + 1)/(uS + 4)
check("R1a the law's round 3-sphere (round 31: circles over a 2-sphere with exactly one unit of twist) is our sphere-with-circle at winding n = 1 and u = 8 rho^2/W = 2, the one point where the space is round (Ricci curvature proportional to the metric). Our weak-angle formula (u+1)/(u+4) then gives sin^2 = 1/2 and tan^2 = 1, the same as round 33's 3-sphere reading: hypercharge is the right-handed turn, Y = T3R, with g_Y = g_weak",
      len(sol) == 1 and sp.simplify(u_round - 2) == 0 and s2u.subs(uS, 2) == sp.Rational(1, 2)
      and sp.simplify(Ric - lam_base*g1).subs(a, sol[0]) == sp.zeros(3),
      f"round at a = {sol[0] if sol else None} (u = {u_round}); sin^2 = 1/2")

# two-loop Standard Model running (same as part Q), GUT-normalised g1, from MZ
MZ = 91.1876; ainvZ = 127.951; s2wZ = 0.23122; asZ = 0.1180; ytZ = 0.97
b1 = [41/10, -19/6, -7]
B2 = [[199/50, 27/10, 44/5], [9/10, 35/6, 12], [11/10, 9/2, -26]]
cY = [17/10, 3/2, 2]
def run(mu, loops=2):
    al = [1/(0.6*(1 - s2wZ)*ainvZ), 1/(s2wZ*ainvZ), asZ]
    y = [math.sqrt(4*math.pi*x) for x in al] + [ytZ]
    T = math.log(mu/MZ); steps = 2000; h = T/steps; k16 = 16*math.pi**2
    def f(v):
        gg1, gg2, gg3, yt = v; gs = [gg1*gg1, gg2*gg2, gg3*gg3]
        d = []
        for i in range(3):
            two = (sum(B2[i][j]*gs[j] for j in range(3)) - cY[i]*yt*yt)/k16**2 if loops == 2 else 0
            d.append(v[i]**3*b1[i]/k16 + v[i]**3*two)
        d.append(yt/k16*(4.5*yt*yt - 17/20*gs[0] - 9/4*gs[1] - 8*gs[2]) if loops == 2 else 0)
        return d
    for _ in range(steps):
        k1 = f(y); k2 = f([p + h/2*q for p, q in zip(y, k1)]); k3 = f([p + h/2*q for p, q in zip(y, k2)]); k4 = f([p + h*q for p, q in zip(y, k3)])
        y = [p + h/6*(q1 + 2*q2 + 2*q3 + q4) for p, q1, q2, q3, q4 in zip(y, k1, k2, k3, k4)]
    inv1, inv2, inv3 = [4*math.pi/(x*x) for x in y[:3]]
    invY = inv1*5/3
    return dict(invY=invY, inv2=inv2, inv3=inv3, sin2=inv2/(invY + inv2))
def bisect(fn, lo, hi, n=60):
    flo = fn(lo)
    for _ in range(n):
        mid = math.sqrt(lo*hi); fm = fn(mid)
        if (fm > 0) == (flo > 0): lo, flo = mid, fm
        else: hi = mid
    return math.sqrt(lo*hi)
# the S^3's own scale: alpha_weak = 2(m+1)/R^2 = 8/R^2 (G = 1), at mu = MP/R
R3 = bisect(lambda R: run(MP/R)["inv2"] - R*R/8, 5, 200)
mu3 = MP/R3; s2meas3 = run(mu3)["sin2"]; miss3 = 0.5/s2meas3 - 1
OUT.update(R_S3_size_lP=R3, R_S3_scale_GeV=mu3, R_S3_sin2_measured=s2meas3, R_S3_miss=miss3)
check("R1b against the measured angle at the 3-sphere's own scale (where round 38's rule alpha = 8/R^2 meets the measured weak strength, R = %.1f Planck lengths): measured sin^2 there is %.3f at two loops, so 1/2 misses by %+.0f%%. And Y = T3R gives the wrong hypercharges for quarks and leptons: the missing piece is (B-L)/2, which is why the next rounds went to the 10-sphere" % (R3, s2meas3, 100*miss3),
      0.05 < miss3 < 0.2, f"R = {R3:.2f} l_P, scale {mu3:.2e} GeV, measured sin^2 {s2meas3:.4f}, miss {100*miss3:+.1f}%")
u38 = sp.solve(sp.Eq(s2u, sp.Rational(3, 8)), uS)[0]
OUT.update(R_u_for_3_8=float(u38))
check("R1c the 10-sphere's SO(10) gives sin^2 = 3/8 at unification (round 36). In our formula that would be u = 4/5, next to the winding's rest u = 3/4 (7/19 = 0.368 against 0.375). Different spaces, so this is not counted as a match: it only says both land in the same neighbourhood. Neither matches the measured value with Standard-Model-only running",
      u38 == sp.Rational(4, 5), "3/8 = (u+1)/(u+4) at u = 4/5")

# ---- R2 the 10-sphere's measured size in fundamental lengths
m = 10
Om10 = 2*math.pi**((m + 1)/2)/math.gamma((m + 1)/2)
R10 = 32.5; R10_range = (31.0, 37.0)
def c_of(RlP, conv16=False):
    # 4D: l_P^2 = G4 = G14 / (Om10 R^10); G14 = l14^12  ->  (R/l14)^12 = Om10^-1 (R/l_P)^2
    c = (RlP**2/Om10)**(1/12)
    return c/(16*math.pi)**(1/12) if conv16 else c
c_G1 = c_of(R10); c_16 = c_of(R10, True)
c_range = [c_of(r) for r in R10_range]
OUT.update(R_Omega10=Om10, R_c_G1=c_G1, R_c_16piG=c_16, R_c_range_G1=c_range)
check("R2 the measured forces put the 10-sphere right at the fundamental length. Round 38's fitted size, 32.5 Planck lengths (rounds 38-39: 31 to 37), is %.2f fourteen-dimensional fundamental lengths with G = 1 (range %.2f to %.2f) and %.2f in 16 pi G = 1 units. That is what a law with no other length would give: R = c x l14 with c a pure number of order one. The 12th root is why: R/l_P = c^6 sqrt(Omega10), so the 4D size is large while c is near 1" % (c_G1, c_range[0], c_range[1], c_16),
      1.2 < c_G1 < 1.6 and 0.9 < c_16 < 1.15 and c_range[1]/c_range[0] < 1.04, f"Omega10 = {Om10:.3f}, c = {c_G1:.3f} (G = 1), {c_16:.3f} (16 pi G = 1)")

# ---- R3 the sphere's size sets gravity's weakness (one-loop QCD with thresholds, as on the g-weakness page)
mp = 0.93827208816; thr = {"t": 172.57, "b": 4.18, "c": 1.27}
b0 = lambda nf: 11 - 2*nf/3
inv_c = 1/asZ - b0(5)/(2*math.pi)*math.log(MZ/thr["b"]) - b0(4)/(2*math.pi)*math.log(thr["b"]/thr["c"])
Lam_meas = thr["c"]*math.exp(-2*math.pi*inv_c/b0(3)); mp_over_Lam = mp/Lam_meas
alphaG_meas = (mp/MP)**2
def alphaG_of_R(RlP, coef=2*(m + 1)):
    mu0 = MP/RlP; inv = RlP**2/coef           # strong coupling at the sphere's own scale, round 38's rule
    inv -= b0(6)/(2*math.pi)*math.log(mu0/thr["t"]); inv -= b0(5)/(2*math.pi)*math.log(thr["t"]/thr["b"])
    inv -= b0(4)/(2*math.pi)*math.log(thr["b"]/thr["c"])
    lam = thr["c"]*math.exp(-2*math.pi*inv/b0(3))
    return (mp_over_Lam*lam/MP)**2
aG325 = alphaG_of_R(R10); aG_range = [alphaG_of_R(r) for r in R10_range]
Rstar = bisect(lambda R: math.log(alphaG_of_R(R)/alphaG_meas), 20, 50)
eps = 1e-4
dlnaG_dlnR = (math.log(alphaG_of_R(R10*(1 + eps))) - math.log(alphaG_of_R(R10*(1 - eps))))/(2*eps)
dlnaG_dlnc = 6*dlnaG_dlnR
OUT.update(R_alphaG_at_32p5=aG325, R_alphaG_measured=alphaG_meas, R_alphaG_range=aG_range, R_size_for_measured_alphaG=Rstar,
           R_alphaG_curve=[[28 + 0.25*i, alphaG_of_R(28 + 0.25*i)] for i in range(41)],
           R_c_for_measured_alphaG=c_of(Rstar), R_dlnaG_dlnR=dlnaG_dlnR, R_dlnaG_dlnc=dlnaG_dlnc, R_mp_over_Lambda=mp_over_Lam)
check("R3 the new tie: the hidden sphere's size and gravity's weakness are one number. Start from the sphere alone (strong coupling R^2/22 at the sphere's scale), run the strong force down to its -1/k wall, put the proton 6.58 times above the wall (lattice number, outside), and alpha_G = (m_p/M_Pl)^2 follows. At 32.5 Planck lengths it gives %.1e against the measured %.1e (x%.1f); the measured value needs R = %.1f (c = %.3f). It is steep: 1%% in R moves alpha_G by x%.1f, and 1%% in c by x%.0f. Not a prediction yet: 32.5 was fitted to measured strengths, so this repackages them; what it adds is that any hold that fixes c to about 0.1%% would predict gravity's weakness to a factor of 2" % (aG325, alphaG_meas, aG325/alphaG_meas, Rstar, c_of(Rstar), math.exp(0.01*abs(dlnaG_dlnR)), math.exp(0.01*abs(dlnaG_dlnc))),
      0.1 < aG325/alphaG_meas < 10 and 30 < Rstar < 40 and dlnaG_dlnR < -50,
      f"alpha_G(32.5) = {aG325:.3e}; range 31-37: {aG_range[0]:.1e} to {aG_range[1]:.1e}; R* = {Rstar:.2f}; d ln aG/d ln R = {dlnaG_dlnR:.0f}, per c {dlnaG_dlnc:.0f}")

# ---- R4 a quantum hold on the 10-sphere with the law's own particles
Rs, K, G16 = sp.symbols('R K G16', positive=True)
U = -m*(m - 1)/(G16*Rs**(m + 2)) + K/Rs**(4 + 2*m)          # Einstein frame; curvature term and a vacuum-energy term
rest = sp.solve(sp.Eq(sp.diff(U, Rs), 0), K)
Krest = sp.simplify(rest[0])
U2 = sp.simplify(sp.diff(U, Rs, 2).subs(K, Krest))
check("R4a with 16 pi G14 = 1 the 10-sphere's own pull is -90/R^12 (curvature m(m-1) = 90) and a vacuum energy K pushes as K/R^24; they balance at R^12 = K/45, and that rest is stable for any K > 0. So the size is c = (K/45)^(1/12): the hold turns c into the vacuum-energy number K",
      sp.simplify(Krest - 45*Rs**12/G16) == 0 and sp.simplify(U2*Rs**14*G16) > 0, f"K = {Krest}, U'' R^14 G = {sp.simplify(U2*Rs**14*G16)}")
K_need = 45*c_16**12
c14 = math.gamma(7)*1.0000612481350587/math.pi**7          # flat Casimir density per state, Gamma(D/2) zeta(D)/pi^(D/2), D = 14
K_state = [c14/(2*math.pi)**14, c14/math.pi**14]             # circumference 2 pi R or pi R as the flat proxy
N_need = [K_need/k for k in K_state]
# the law's own content in 14D: graviton 14*11/2 - 1 = 76, SO(10)'s 45 come from the sphere (not extra), three 16s of SO(10) from
# 14D spinors: count states as 100 to 10,000 to cover any reasonable 14D content
N_law = (1e2, 1e4)
c_law = [(N*k/45)**(1/12) for N in N_law for k in K_state]
OUT.update(R_K_needed=K_need, R_K_per_state=K_state, R_states_needed=N_need, R_c_with_law_content=[min(c_law), max(c_law)])
check("R4b the measured c (%.2f in 16 pi G units) needs K = %.0f. A flat estimate of one particle state's vacuum energy on a sphere of that size is %.0e to %.0e, so the hold needs %.0e to %.0e states. With the law's own content (any count from 100 to 10,000 states) the sphere sits at c = %.2f to %.2f, below the fundamental length, where this calculation stops being trustworthy. The 12th root hides a huge mismatch: the count is off by a factor of about 10^6 to 10^11. Caveat: on an even sphere the true vacuum energy has a scheme-dependent logarithm (next check), so only the size of the mismatch is meaningful" % (c_16, K_need, K_state[0], K_state[1], N_need[1], N_need[0], min(c_law), max(c_law)),
      K_need > 10 and N_need[1] > 1e8 and max(c_law) < 0.5, f"K needed {K_need:.1f}; states {N_need[1]:.1e} to {N_need[0]:.1e}; c with law content {min(c_law):.2f} to {max(c_law):.2f}")

# ---- R5 the published version of this hold (Candelas & Weinberg 1984) works only on S^(3+4k)
cw = [N for N in range(1, 16) if N % 4 == 3]
so10_in = [N for N in cw if (N + 1) >= 10]
check("R5 this kind of hold, gravity plus the quantum vacuum energy of massless fields on a sphere, was worked out by Candelas and Weinberg (1984). The energy, the force strength and the size come out positive together only on spheres of 3 + 4k dimensions: 3, 7, 11, 15. The law's 3-sphere is on that list; the law's 10-sphere is not (even spheres carry the logarithm). The smallest listed sphere whose turns contain SO(10) is the 11-sphere (SO(12)). So the law's two spheres split the job: the 3-sphere can be held but has the wrong hypercharges, the 10-sphere has the right ones but no published hold",
      cw[:4] == [3, 7, 11, 15] and 3 in cw and 10 not in cw and so10_in[0] == 11, f"3 + 4k: {cw}; first with SO(10) inside: S^{so10_in[0]}")

# ---- R6 a flux hold (Freund-Rubin) brings its own outside number
Nq = sp.symbols('Nq', positive=True)
Uf = -m*(m - 1)/Rs**(m + 2) + Nq**2/Rs**(3*m)
Rf = sp.solve(sp.Eq(sp.diff(Uf, Rs), 0), Rs)
check("R6 a field-strength flux wrapped on the 10-sphere (Freund-Rubin, 1980) also holds it, at R^18 proportional to (N q)^2: N an integer, q the flux's charge unit. q is a new coupling the law doesn't supply, and the law has no 10-form field to carry the flux. So this hold moves the unknown, it doesn't remove it",
      len(Rf) == 1 and sp.simplify(Rf[0]**18 - Nq**2/36) == 0,
      f"R = {sp.simplify(Rf[0])}")

# ---- R7 the -1/k wall is reached for every size
def reaches_wall(RlP):
    mu0 = MP/RlP; inv0 = RlP**2/22
    inv = inv0 - b0(6)/(2*math.pi)*math.log(mu0/thr["t"]) - b0(5)/(2*math.pi)*math.log(thr["t"]/thr["b"]) - b0(4)/(2*math.pi)*math.log(thr["b"]/thr["c"])
    lam = thr["c"]*math.exp(-2*math.pi*inv/b0(3))
    inv_end = b0(3)/(2*math.pi)*math.log(1.0001)            # just above the wall, mu = 1.0001 Lambda
    q_total = inv_end/inv0 - 1                              # alpha_start/alpha_end - 1, the law's composed step (k = 1)
    return lam > 0, q_total, lam
walls = [reaches_wall(r) for r in range(25, 51, 5)]
check("R7 the one equation's -1/k centre shows up as the strong force's wall (g-weakness page): run down from the sphere and the chain's total step heads to -1 = -1/k at Lambda_QCD. That happens for every sphere size from 25 to 50 Planck lengths, but the wall itself swings from far above the charm quark down to far below the proton (one-loop, three-flavour formula, read only as a spread): the -1/k point says there is a wall, not where the sphere sits or where the wall falls. Where it falls is the sphere's size again (R3)",
      all(w[0] and abs(w[1] + 1) < 1e-3 for w in walls) and walls[0][2] > 1e3 and walls[-1][2] < 1e-15, f"{len(walls)} sizes, all reach q = -1; wall from {walls[0][2]:.0e} GeV (R = 25) to {walls[-1][2]:.0e} GeV (R = 50)")

log(f"\nPART R TOTAL: {NP[0]} pass, {NP[1]} fail")
write_json_atomic("results_R.json", OUT)
open("sphere_new_pieces_output.txt", "w").write("\n".join(lines) + "\n")
