"""Part Q of the new-force DRAFT (Nov 27 2026): a reason, a hold and a precision check for section 15's near-hit.
Section 15 found one near-hit: reading the wound circle's force as the electric force with unit e, three circles wound (1,1,1)
(the cube's body diagonal) give the measured strength ratio to 2.5%. Three things to look for: a reason in the operation
for the electric reading and for the cube, a hold that keeps the sphere above the fundamental length, and whether the 2.5% survives
a more precise calculation.
  Q1 the geometry's own electric arrow: the one that stands still on one fiber; Q2 the circle alone can't be the electric force;
  Q3 that fixes the weak angle at the winding's rest: sin^2 = 7/19 for every winding; Q4 against the measured angle;
  Q5 the cube: what picks it, and whether it still matters; Q6 a hold (vacuum energy) moves the angle;
  Q7 the fundamental length puts a floor on the angle; Q8 how much vacuum energy the measured angle needs;
  Q9 two-loop running and the matching scale: the 2.5% and the 18%.
Independent of the other scripts (shared inputs from new_force_core.py): writes Q_ keys to results_Q.json and sphere_reason_output.txt."""
import math, itertools, json
import sympy as sp
from new_force_core import R_lP, MP, write_json_atomic

lines = []; NP = [0, 0]; OUT = {}
def log(s=""):
    print(s); lines.append(s)
def check(name, ok, detail=""):
    NP[0 if ok else 1] += 1
    log(("PASS  " if ok else "FAIL  ") + name + (f"   [{detail}]" if detail else ""))

log("== Q. A reason, a hold and a precision check for the near-hit")
th, ph, ps = sp.symbols('theta phi psi', real=True)
rho, a, n = sp.symbols('rho a n', positive=True)
X = [th, ph, ps]
A = n*sp.cos(th)/2
g = sp.Matrix([[rho**2, 0, 0], [0, rho**2*sp.sin(th)**2 + a**2*A**2, a**2*A], [0, a**2*A, a**2]])
Kx = [-sp.sin(ph), -sp.cot(th)*sp.cos(ph), n/2*sp.cos(ph)/sp.sin(th)]
Ky = [sp.cos(ph), -sp.cot(th)*sp.sin(ph), n/2*sp.sin(ph)/sp.sin(th)]
Kz = [0, 1, 0]; Kp = [0, 0, 1]
def lie(K):
    return sp.Matrix(3, 3, lambda i, j: sp.simplify(sum(K[l]*sp.diff(g[i, j], X[l]) + g[l, j]*sp.diff(K[l], X[i]) + g[i, l]*sp.diff(K[l], X[j]) for l in range(3))))
def comm(U, V): return [sp.simplify(sum(U[l]*sp.diff(V[i], X[l]) - V[l]*sp.diff(U[i], X[l]) for l in range(3))) for i in range(3)]
def nrm(K): return sp.simplify(sum(g[i, j]*K[i]*K[j] for i in range(3) for j in range(3)))
def avg(e): return sp.simplify(sp.integrate(sp.integrate(e*sp.sin(th), (th, 0, sp.pi)), (ph, 0, 2*sp.pi))/(4*sp.pi))
# ---- Q1 the electric arrow
Q = [Kz[i] - n/2*Kp[i] for i in range(3)]
Q2 = nrm(Q); Q2avg = avg(Q2); Kz2avg = avg(nrm(Kz))
W = a**2*n**2
check("Q1 the geometry has its own candidate for the electric force: of the four arrows (three sphere turns and the circle), exactly one combination, Q = Kz - (n/2) circle, stands still on the circle over the north pole, the way the photon is the one combination the Higgs leaves alone. Its squared length is rho^2 sin^2 + (W/4)(1 - cos)^2, zero at the pole, and it averages 2 rho^2/3 + W/3 (the cross term averages to zero)",
      lie(Q) == sp.zeros(3) and sp.simplify(Q2 - (rho**2*sp.sin(th)**2 + W/4*(1 - sp.cos(th))**2)) == 0 and Q2.subs(th, 0) == 0
      and sp.simplify(Q2avg - (sp.Rational(2, 3)*rho**2 + W/3)) == 0 and sp.simplify(Kz2avg - (sp.Rational(2, 3)*rho**2 + W/12)) == 0,
      "<|Q|^2> = 2 rho^2/3 + W/3; stabilizer dimension (k+3) - (k+2) = 1 for k circles")
# ---- Q2 the circle alone can't be the electric force
cz = comm(Kz, Kx); cp = comm(Kp, Kx)
check("Q2 the W bosons (the Kx, Ky turns) carry electric charge 1, and the circle alone gives them charge 0 (it commutes with every sphere turn), while Q gives them charge 1 through its Kz part. So the electric force must include a sphere turn: the circle is the hypercharge piece, Y = -(n/2) x (circle step), unit n/2. The 'electric' readings of section 15, where the circle alone is the electric force, are ruled out by the W's charge, and the 2.5% came from one of those",
      ([sp.simplify(x - y) for x, y in zip(cz, Ky)] == [0, 0, 0] or [sp.simplify(x + y) for x, y in zip(cz, Ky)] == [0, 0, 0]) and cp == [0, 0, 0],
      f"[Kz, Kx] = {'-' if sp.simplify(cz[0] + Ky[0]) == 0 else ''}Ky (charge 1), [circle, Kx] = 0")
# ---- Q3 the weak angle
u = sp.symbols('u', positive=True); Wv = sp.symbols('W', positive=True)
s2 = sp.simplify(((sp.Rational(2, 3)*rho**2 + Wv/12)/(sp.Rational(2, 3)*rho**2 + Wv/3)).subs(rho, sp.sqrt(u*Wv/8)))
t2 = sp.simplify(((sp.Rational(2, 3)*rho**2 + Wv/12)/(Wv/4)).subs(rho, sp.sqrt(u*Wv/8)))
u_rest = sp.Rational(3, 4)
check("Q3 with the electric force from the geometry, sin^2(weak angle) = (1/g2^2)/(1/e^2) = (u+1)/(u+4), with u = 8 rho^2/W the sphere's size against the winding. At the winding's own rest (u = 3/4) this is 7/19 = 0.368 and tan^2 = 7/12, for every winding number and any number of circles: the hypercharge unit n/2 moves with the winding, so the dial cancels",
      sp.simplify(s2 - (u + 1)/(u + 4)) == 0 and s2.subs(u, u_rest) == sp.Rational(7, 19) and t2.subs(u, u_rest) == sp.Rational(7, 12),
      "sin^2 = 7/19, tan^2 = 7/12 at u = 3/4")

# ---- running: one and two loops, GUT-normalised g1, start at MZ (MSbar)
MZ = 91.1876; ainvZ = 127.951; s2wZ = 0.23122; asZ = 0.1180; ytZ = 0.97
b1 = [41/10, -19/6, -7]
B2 = [[199/50, 27/10, 44/5], [9/10, 35/6, 12], [11/10, 9/2, -26]]
cY = [17/10, 3/2, 2]
def run(mu, loops=2):
    al = [1/(0.6*(1 - s2wZ)*ainvZ), 1/(s2wZ*ainvZ), asZ]
    y = [math.sqrt(4*math.pi*x) for x in al] + [ytZ]
    T = math.log(mu/MZ); steps = 4000; h = T/steps; k16 = 16*math.pi**2
    def f(v):
        g1, g2, g3, yt = v; gs = [g1*g1, g2*g2, g3*g3]
        d = []
        for i in range(3):
            gi = v[i]; two = (sum(B2[i][j]*gs[j] for j in range(3)) - cY[i]*yt*yt)/k16**2 if loops == 2 else 0
            d.append(gi**3*b1[i]/k16 + gi**3*two)
        d.append(yt/k16*(4.5*yt*yt - 17/20*gs[0] - 9/4*gs[1] - 8*gs[2]) if loops == 2 else 0)
        return d
    for _ in range(steps):
        k1 = f(y); k2 = f([p + h/2*q for p, q in zip(y, k1)]); k3 = f([p + h/2*q for p, q in zip(y, k2)]); k4 = f([p + h*q for p, q in zip(y, k3)])
        y = [p + h/6*(q1 + 2*q2 + 2*q3 + q4) for p, q1, q2, q3, q4 in zip(y, k1, k2, k3, k4)]
    inv1, inv2, inv3 = [4*math.pi/(x*x) for x in y[:3]]
    invY = inv1*5/3; invEM = invY + inv2
    return dict(invY=invY, inv2=inv2, invEM=invEM, sin2=inv2/invEM, ratio2EM=invEM/inv2)
M0 = MP/R_lP
one, two = run(M0, 1), run(M0, 2)
# one-loop closed form, as in sections 12-15
Lg = math.log(M0/MZ)/(2*math.pi)
inv0 = [0.6*(1 - s2wZ)*ainvZ, s2wZ*ainvZ, 1/asZ]
cf = [i - b*Lg for i, b in zip(inv0, b1)]
OUT.update(Q_scale_GeV=M0, Q_one_loop=one, Q_two_loop=two)
# ---- Q4 against the measured angle
s_meas = two["sin2"]
u_meas = (4*s_meas - 1)/(1 - s_meas)
miss = 7/19/s_meas - 1
OUT.update(Q_sin2_at_rest=7/19, Q_sin2_measured=s_meas, Q_miss_at_rest=miss, Q_u_measured=u_meas)
check("Q4 measured at 5.2e17 GeV the angle is sin^2 = 0.449 (two loops; one loop 0.449 too), so 7/19 misses by 18%. The grand-unified value is 3/8 = 0.375, close to 7/19 but also far from the measured one (the Standard Model's forces don't meet). The measured angle needs u = 1.44: the sphere about 1.38 times bigger than the winding's rest",
      abs(one["invY"] - cf[0]*5/3) < 1e-6 and abs(one["inv2"] - cf[1]) < 1e-6 and 0.44 < s_meas < 0.46 and -0.20 < miss < -0.16 and 1.3 < u_meas < 1.6,
      f"two loops: sin^2 = {s_meas:.4f} (one loop {one['sin2']:.4f}); 7/19 misses by {100*miss:.1f}%; u needed {u_meas:.3f}, rho/rho_rest = {math.sqrt(u_meas/0.75):.2f}")
# ---- Q5 the cube
sym = []
for v in itertools.product(range(-3, 4), repeat=3):
    if v == (0, 0, 0) or math.gcd(math.gcd(abs(v[0]), abs(v[1])), abs(v[2])) != 1: continue
    if all(tuple(v[i] for i in p) in (v, tuple(-x for x in v)) for p in itertools.permutations(range(3))): sym.append(v)
check("Q5 the cube has a reason only in a narrow sense: with three equal circles, (1,1,1) is the only primitive winding (up to sign) that treats the three alike. Nothing in our law asks for three circles (a link to the three directions of space would be a guess), and with the geometry's electric force the cube gives the same 7/19 as everything else, because the angle no longer depends on the winding. So the cube no longer carries the near-hit",
      sorted(sym) == [(-1, -1, -1), (1, 1, 1)] and s2.subs(u, u_rest) == sp.Rational(7, 19), f"symmetric primitive windings: {sym}")
# ---- Q6 a hold moves the angle
r, Kk, Ws = sp.symbols('rho K W', positive=True)
U = -2/r**4 + Ws/(8*r**6) + Kk/r**9
Ksol = sp.solve(sp.diff(U, r), Kk)[0]
Kform = r**3*Ws*(8*r**2/Ws - sp.Rational(3, 4))/9
U2 = sp.simplify((sp.diff(U, r, 2)*r**6).subs(Kk, Ksol).subs(r, sp.sqrt(u*Ws/8)))
check("Q6 add the sphere's own vacuum energy (section 13's hold, same rough form): U = -2/rho^4 + W/(8 rho^6) + K/rho^9. The sphere then rests at any u you like, with K = rho^3 W (u - 3/4)/9, and the rest is stable whenever u > 0.45 (rho^6 U'' = 40 - 18/u). More fermions than bosons (K > 0) push u above 3/4 and the angle up; more bosons push it down to at most 0.33. So with a hold, the angle is set by the particle content, anywhere from 0.33 to 1",
      sp.simplify(Ksol - Kform) == 0 and sp.simplify(U2 - (40 - 18/u)) == 0, "K = rho^3 W (u - 3/4)/9; rho^6 U'' = 40 - 18/u; sin^2 range (0.326, 1)")
# ---- Q7 the fundamental length puts a floor on the angle
def rho_over_lD(uv, k, N, detfac, invEM):
    Wp = 48*invEM/(uv + 4); av = math.sqrt(Wp/N); rv = math.sqrt(uv*Wp/8)
    lD = (4*math.pi*rv**2*(2*math.pi*av)**k*detfac)**(1/(k + 4)); return rv/lD, rv, av, Wp, lD
def floor_u(k, N, detfac, invEM, c=1.0):
    lo, hi = 1e-6, 1e7
    if rho_over_lD(0.45, k, N, detfac, invEM)[0] >= c: return 0.45
    for _ in range(200):
        mid = math.sqrt(lo*hi)
        if rho_over_lD(mid, k, N, detfac, invEM)[0] < c: lo = mid
        else: hi = mid
    return hi
s_of = lambda uv: (uv + 1)/(uv + 4)
cases = {"one circle, n = 1": (1, 1, 1.0), "one circle, n = 2": (1, 4, 1.0), "cube (1,1,1)": (3, 3, 1.0), "hexagonal long diagonal": (2, 3, math.sqrt(3)/2)}
floors = {kname: s_of(floor_u(*cv, two["invEM"])) for kname, cv in cases.items()}
rat_meas = {kname: rho_over_lD(u_meas, *cv, two["invEM"])[0] for kname, cv in cases.items()}
c16 = (16*math.pi)**0.2
floor16 = s_of(floor_u(1, 1, 1.0, two["invEM"], c16))
OUT.update(Q_sin2_floor=floors, Q_rho_over_lD_at_measured=rat_meas, Q_sin2_floor_n1_in_16piG7_units=floor16)
check("Q7 asking the sphere to sit at least one fundamental length across puts a floor under the angle, since a bigger sphere means a bigger angle: sin^2 >= 0.46 for one circle wound once, 0.39 wound twice, 0.78 for the cube and 0.61 for the hexagonal torus. The measured 0.449 clears only the circle wound twice (sphere at 1.13 fundamental lengths). Wound once it sits just under, at 0.98; the cube and the hexagonal torus put it at 0.58 and 0.77, so the cube fails the fundamental length even with a hold. The floor is also soft: counted in units where 16 pi G7 = 1 (2.19 fundamental lengths), the n = 1 floor jumps to 0.99. So 'about at the fundamental length' is as close as it can be called",
      0.45 < floors["one circle, n = 1"] < 0.47 and 0.37 < floors["one circle, n = 2"] < 0.40 and 0.75 < floors["cube (1,1,1)"] < 0.81
      and 0.58 < floors["hexagonal long diagonal"] < 0.65 and 1.05 < rat_meas["one circle, n = 2"] < 1.2 and rat_meas["cube (1,1,1)"] < 0.65 and 0.95 < rat_meas["one circle, n = 1"] < 1.0 and floor16 > 0.9,
      "; ".join(f"{k}: floor {floors[k]:.3f}, measured angle gives rho/lD = {rat_meas[k]:.2f}" for k in cases) + f"; n = 1 floor in 16 pi G7 units {floor16:.2f}")
# ---- Q8 how much vacuum energy the measured angle needs (n = 1, the 7D case section 13 treated)
_, rv, av, Wp, l7 = rho_over_lD(u_meas, 1, 1, 1.0, two["invEM"])
L = c16*l7
K_meas = (rv/L)**3*(Wp/L**2)*(u_meas - 0.75)/9
Nres = json.load(open("results_N.json"))
Kdof = Nres["N_K_per_dof"]
states = [K_meas/Kdof[0], K_meas/Kdof[1]]
OUT.update(Q_K_measured_n1=K_meas, Q_states_needed_n1=states, Q_rho_a_l7_planck=[rv, av, l7])
check("Q8 rough: for one circle wound once, the measured angle needs K of about 0.008 in section 13's units, which by the same flat-space proxy is about 400 to 50,000 more fermion than boson states on the hidden space. That is fewer than section 13's weak-strength estimate but still far more than the Standard Model's surplus, so the hold works in principle and is, again, set by the particle content",
      0.005 < K_meas < 0.012 and 300 < states[0] < 500 and 4e4 < states[1] < 6e4,
      f"K = {K_meas:.4f}; states {states[0]:.0f} to {states[1]:.0f}; rho = {rv:.1f}, a = {av:.1f}, l7 = {l7:.1f} Planck lengths")
# ---- Q9 precision: two loops and the matching scale
r48 = 48/21
scales = {"x 1/2": M0/2, "1/a (5.2e17 GeV)": M0, "x 2": 2*M0, "1/rho at the cube's rest": M0/math.sqrt(9/32),
          "1/l9 for the cube": M0*0.94}
old = {k: r48/run(m, 2)["ratio2EM"] - 1 for k, m in scales.items()}
new = {k: (7/19)/run(m, 2)["sin2"] - 1 for k, m in scales.items()}
miss1 = r48/one["ratio2EM"] - 1; miss2 = r48/two["ratio2EM"] - 1
OUT.update(Q_old_reading_miss_one_two=[miss1, miss2], Q_old_reading_miss_by_scale=old, Q_geometric_miss_by_scale=new)
check("Q9 the 2.5% itself survives the precise running: at two loops the old reading's ratio is still within about 2.5% of 48/21, and moving the matching scale by a factor of 2 either way, or to the sphere's or the fundamental size, shifts it by about 1 point. It just stops mattering, since Q2 rules that reading out; the geometric reading's 18% miss also stands at two loops and every matching scale. Not computed: the corrections from the hidden space's own tower of heavy copies, which could add a few percent",
      0.015 < abs(miss2) < 0.035 and abs(miss2 - miss1) < 0.01 and max(abs(v - miss2) for v in old.values()) < 0.015
      and all(-0.21 < v < -0.15 for v in new.values()),
      f"old reading miss: one loop {100*miss1:+.2f}%, two loops {100*miss2:+.2f}%; by scale " + ", ".join(f"{k}: {100*v:+.2f}%" for k, v in old.items())
      + "; geometric 7/19 miss by scale " + ", ".join(f"{100*v:+.1f}%" for v in new.values()))

# ---- Q10 (follow-up, Nov 27 night) does anything in our law pin the sphere at exactly one fundamental length?
lsq, cc, f = sp.symbols('l2 c', positive=True), None, sp.Function('f')
lsq = sp.symbols('l2', positive=True); cc = sp.symbols('c', real=True); Kq = sp.symbols('K', positive=True)
Uq = -2/r**4 + Ws/(8*r**6) + Kq/r**9
diffq = sp.expand(sp.simplify((Uq.subs(r, lsq/r) - cc*Uq)*r**9))
coeffs = sp.Poly(diffq, r).coeffs()
inv_sym = sp.solve(coeffs, [lsq, cc], dict=True)
aa, uu_ = sp.symbols('a u', real=True)
fixed = sp.solve(sp.Eq(1 + aa, 1/(1 + aa)), aa)
Vsym = f(uu_**2)
check("Q10 nothing in the law we have been using asks for it. The hold U = -2/rho^4 + W/(8 rho^6) + K/rho^9 has no size it treats as special: no inversion rho -> l^2/rho maps it to a multiple of itself, so its rest moves smoothly with K (section 13) and the fundamental length enters only as the place below which we stop trusting the picture. The one place the repo has a special size is the circle operation's inverse at k = 1, which is T-duality (string-theory page): its only fixed point is a = 0 (the self-dual size), and any potential that respects the inversion is flat there. But that needs strings wound on a circle, which our law doesn't have; a sphere has no non-contractible loops (the wound space has only n-fold ones), and flat is a stationary point, not a hold",
      inv_sym == [] and sorted(fixed) == [-2, 0] and sp.diff(Vsym, uu_).subs(uu_, 0) == 0,
      f"no (l^2, c) solves U(l^2/rho) = c U(rho); 1 + a = 1/(1 + a) only at a = 0 (a = -2 is past the wall a = -1)")
# ---- Q11 and the convention that route would pick
ls_over_l10 = ((2*math.pi)**7/(16*math.pi))**(-1/8)
ls_over_u10 = ((2*math.pi)**7)**(-1/8)
OUT.update(Q_selfdual_size_over_l10=[ls_over_l10, ls_over_u10])
check("Q11 if that route were borrowed anyway, it picks a third convention, the string length, and leaves it tied to the plain fundamental length through the string coupling, another free dial. Even at that coupling's own self-dual value (1, the order dial's do-nothing point), in ten dimensions where the factors are known (16 pi G10 = (2 pi)^7 g_s^2 alpha'^4) the self-dual size is 0.33 plain fundamental lengths, 0.20 in 16 pi G units: below the floor, not at 1. So no convention comes out at 'exactly one', and the near-hit closes",
      0.30 < ls_over_l10 < 0.36 and 0.18 < ls_over_u10 < 0.22, f"l_s/l10 = {ls_over_l10:.3f}; l_s/(16 pi G10)^(1/8) = {ls_over_u10:.3f}")

log(f"\nPART Q TOTAL: {NP[0]} pass, {NP[1]} fail")
write_json_atomic("results_Q.json", OUT)
open("sphere_reason_output.txt", "w").write("\n".join(lines) + "\n")
