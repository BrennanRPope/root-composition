"""Checks for 7.2.9, the jet solver. Exact rationals wherever the claim is exact; floats only where a
limit or a known closed form (cos, the heat kernel) is compared. Each check well under 1 s.
Run through tools/run_checks.py.
"""
import math, time
T0 = time.time()
from fractions import Fraction as Fr
from math import comb, factorial
from jets import Jet, D, S, lower, solve, law, law_inv, forward, backward, symmetric
from jets import exp, log, sqrt, atan, sin, cos, integrate

passed = failed = 0


def check(name, ok):
    global passed, failed
    print(("PASS " if ok else "FAIL ") + name)
    passed += bool(ok)
    failed += (not ok)


k = Fr(1, 3)
a = Jet([Fr(2), Fr(-1, 2), Fr(3, 7), Fr(1, 5), Fr(-2, 3), Fr(1, 9)], k)
b = Jet([Fr(-1), Fr(4, 3), Fr(0), Fr(-5, 2), Fr(1, 4), Fr(2)], k)
c = Jet([Fr(1, 2), Fr(1), Fr(-1), Fr(2), Fr(0), Fr(-1, 3)], k)

# --- J: the algebra -----------------------------------------------------------------------------
check("J1a a jet is samples: the product's samples are the samples multiplied point by point",
      (a * b).samples() == [x * y for x, y in zip(a.samples(), b.samples())])
check("J1b commutative and associative (a ring), with 1 as identity",
      (a * b).c == (b * a).c and ((a * b) * c).c == (a * (b * c)).c and (a * 1).c == a.c)
eps = Jet([0, 1, 0, 0, 0, 0], k)
check("J1c the step's corner: eps*eps = eps(t-k)·... + k*eps, i.e. eps^2 = k*eps at order 1",
      lower(eps * eps, 1).c == [0, k])

ok = True
for j in range(1, 6):
    tj = Jet([0] * j + [1] + [0] * (5 - j), k)
    want = [0] * (j - 1) + [j] + [0] * (5 - j)
    ok &= D(tj).c == want
check("J2a power rule is exact at every step: D t(t-k)...(t-(j-1)k) = j * t(t-k)...  (j = 1..5)", ok)
check("J2b the sum back undoes the rate: D(S(a)) = a", D(S(a)).c == a.c)
lhs = D(a * b)
rhs = D(a) * lower(b, 4) + lower(a, 4) * D(b) + k * D(a) * D(b)
check("J2c product rule with the corner: D(ab) = Da·b + a·Db + k·Da·Db", lhs.c == rhs.c)
# Leibniz with Pascal: D^2(ab) = D^2a b + 2 Da Db + a D^2b at k = 0
a0, b0 = Jet(a.c, 0), Jet(b.c, 0)
l2 = D(D(a0 * b0))
r2 = D(D(a0)) * lower(b0, 3) + 2 * lower(D(a0), 3) * lower(D(b0), 3) + lower(a0, 3) * D(D(b0))
check("J2d at k = 0 the second rate follows Pascal's row 1, 2, 1 (Leibniz)", l2.c == r2.c)

# J3 the law: relative rates on one step combine by o_k
f1, g1 = Jet([Fr(3), Fr(2)], k), Jet([Fr(-2), Fr(5)], k)
r = lambda j: j.c[1] / j.c[0]
check("J3a relative rates combine by the law: r(fg) = r(f) + r(g) + k r(f) r(g)",
      r(f1 * g1) == law(r(f1), r(g1), k))
check("J3b the slope of one step is the lift: f(k)/f(0) = 1 + k r(f)", f1.at(k) / f1.at(0) == 1 + k * r(f1))
check("J3c at k = 0 the law is plain adding: relative rates (log-derivatives) add",
      r(Jet([Fr(3), Fr(2)], 0) * Jet([Fr(-2), Fr(5)], 0)) == r(f1) + r(g1))

# J4 the inverse: blocked exactly by a sample on the wall
check("J4a a * (1/a) = 1", (a * a.inv()).c == [1, 0, 0, 0, 0, 0])
w = Jet.from_samples([Fr(1), Fr(2), Fr(0), Fr(5), Fr(1), Fr(3)], k)   # third sample on the wall
try:
    w.inv()
    blocked = False
except ZeroDivisionError:
    blocked = True
check("J4b no inverse when a sample is 0 (the wall), even with value 1 and rate 3", blocked)
w0 = Jet(w.c, 0)
check("J4c ... but the same coefficients at k = 0 have an inverse (only the value counts)",
      (w0 * w0.inv()).c == [1, 0, 0, 0, 0, 0])

# J5 k -> 0 merges the samples into the Taylor jet
kk = 1e-3
j5 = Jet.from_samples([math.exp(i * kk) for i in range(5)], kk)
check("J5 samples of e^t taken k = 0.001 apart: rungs -> 1, 1, 1, 1 (Taylor) as k -> 0 %s" %
      [round(x, 2) for x in j5.rungs()[:4]], all(abs(x - 1) < 0.01 for x in j5.rungs()[:4]))

# --- E: exponential growth y' = lam y -----------------------------------------------------------
lam = Fr(3, 2)
y = solve(lambda t, y: lam * y, Fr(1), 6, k)
wp = [Fr(0)]
for _ in range(6):
    wp.append(law(wp[-1], lam, k))
check("E1a at step k the solver gives (1 + k lam)^i: the lift of i steps of rate lam",
      y.samples() == [(1 + k * lam) ** i for i in range(7)])
check("E1b ... which is the law's power: 1 + k (lam o_k lam o_k ... ) (wpow in Lean)",
      y.samples() == [1 + k * x for x in wp])
y0 = solve(lambda t, y: lam * y, Fr(1), 6, 0)
check("E1c at k = 0 the same code gives rungs lam^j: the Taylor series of e^(lam t)",
      y0.rungs() == [lam ** j for j in range(7)])
errs = [abs((1 + 1.5 / N) ** N - math.exp(1.5)) for N in (10, 100, 1000)]
check("E1d shrinking the step: (1 + lam/N)^N -> e^lam, error ~ 1/N %s" % [f"{e:.1e}" for e in errs],
      errs[0] > 8 * errs[1] and errs[1] > 8 * errs[2])

# --- O: the harmonic oscillator x'' = -om^2 x ---------------------------------------------------
om = Fr(2)
osc = lambda t, s: [s[1], -om * om * s[0]]
xv = solve(osc, [Fr(1), Fr(0)], 8, 0)
check("O1 one solver, k = 0: x rungs 1, 0, -4, 0, 16, ... (cos 2t's Taylor series)",
      xv[0].rungs() == [1, 0, -4, 0, 16, 0, -64, 0, 256])
xs = solve(osc, [Fr(1), Fr(0)], 6, k)
E = lambda x, v: x * x + v * v / (om * om)
energies = [E(xs[0].at(i * k), xs[1].at(i * k)) for i in range(7)]
check("O2a step k (explicit): energy grows by exactly 1 + k^2 om^2 each step",
      all(energies[i + 1] == energies[i] * (1 + k * k * om * om) for i in range(6)))
i_om = 1j * float(om)
check("O2b explicit step at rate i*om has |m|^2 = 1 + k^2 om^2 (each step leaves the circle)",
      abs(abs(forward(i_om, float(k))) ** 2 - (1 + float(k * k * om * om))) < 1e-12)
check("O2c implicit step: |m|^2 = 1/(1 + k^2 om^2) (spirals in)",
      abs(abs(backward(i_om, float(k))) ** 2 - 1 / (1 + float(k * k * om * om))) < 1e-12)
check("O2d half forward then half back (symmetric): |m| = 1, stays on the circle",
      abs(abs(symmetric(i_om, float(k))) - 1) < 1e-12)
# exact, in the real plane with rationals: symmetric step keeps the energy over 12 steps
def sym_step(x, v, kk, om):
    th = kk / 2                       # solve (I - th A) s' = (I + th A) s for A = [[0,1],[-om^2,0]]
    rx, rv = x + th * v, v - th * om * om * x
    det = 1 + th * th * om * om
    return (rx + th * rv) / det, (rv - th * om * om * rx) / det
x_, v_ = Fr(1), Fr(0)
ok = True
for _ in range(12):
    x_, v_ = sym_step(x_, v_, k, om)
    ok &= E(x_, v_) == 1
check("O3 symmetric step, exact rationals: energy stays exactly 1 for 12 steps", ok)
lam_ = Fr(5, 7)
check("O4a implicit step = explicit step run backwards: backward(lam) * forward(-lam) = 1",
      backward(lam_, k) * forward(-lam_, k) == 1)
check("O4b ... because its slope is the lift of the law's inverse: 1 + k law_inv(-lam, k) = 1/(1 - k lam)",
      1 + k * law_inv(-lam_, k) == 1 / (1 - k * lam_))
check("O4c explicit step is not undone by reversing time: forward(lam) forward(-lam) = 1 - k^2 lam^2",
      forward(lam_, k) * forward(-lam_, k) == 1 - k * k * lam_ * lam_)
check("O4d symmetric step is: symmetric(lam) * symmetric(-lam) = 1", symmetric(lam_, k) * symmetric(-lam_, k) == 1)
T, N = 2 * math.pi, 200
kf = T / N
def run(step):
    z = 1 + 0j
    for _ in range(N):
        z *= step(i_om, kf)
    return z
zf, zs = run(forward), run(symmetric)
check("O5 one full turn T = 2pi, 200 steps: explicit drifts to radius %.2f, symmetric stays at 1.000 "
      "and lands within %.3f of the exact point" % (abs(zf), abs(zs - complex(math.cos(2 * T), math.sin(2 * T)))),
      abs(zf) > 1.4 and abs(abs(zs) - 1) < 1e-12 and abs(zs - complex(math.cos(2 * T), math.sin(2 * T))) < 0.05)

# --- N: a nonlinear one, where the textbook needs a trick -------------------------------------
yq = solve(lambda t, y: y * y, Fr(1), 10, 0)
check("N1 y' = y^2, y(0) = 1: rungs j! (series 1 + t + t^2 + ... = 1/(1 - t)), no separation of variables",
      yq.rungs() == [factorial(j) for j in range(11)])
ra = [yq.c[j] / yq.c[j + 1] for j in range(10)]
check("N2 the jet sees the blow-up: rung ratios give radius 1 = the time y runs off to infinity",
      all(x == 1 for x in ra))
ya = solve(lambda t, y: t + y * y, Fr(0), 30, 0)
def rk4(t1, n=400):
    hh, t, yy = t1 / n, 0.0, 0.0
    f = lambda t, y: t + y * y
    for _ in range(n):
        k1 = f(t, yy); k2 = f(t + hh / 2, yy + hh * k1 / 2)
        k3 = f(t + hh / 2, yy + hh * k2 / 2); k4 = f(t + hh, yy + hh * k3)
        yy += hh * (k1 + 2 * k2 + 2 * k3 + k4) / 6; t += hh
    return yy
check("N3 y' = t + y^2 (no elementary answer): the jet at t = 0.5 matches a fine Runge-Kutta run to 1e-9 "
      "(%.10f)" % float(ya.at(0.5)), abs(float(ya.at(0.5)) - rk4(0.5)) < 1e-9)

# --- H: the heat equation u_t = u_xx ------------------------------------------------------------
def heat_lift(q, h):
    """The jet second difference D_h D_-h on e^{iqx}: -(4/h^2) sin^2(qh/2) (the mode's rate)."""
    return -(4 / h ** 2) * math.sin(q * h / 2) ** 2
h = 2 * math.pi / 32
q = 3
xs_ = [i * h for i in range(32)]
u = [math.sin(q * x) for x in xs_]
lap = [(u[(i + 1) % 32] - 2 * u[i] + u[i - 1]) / h ** 2 for i in range(32)]
check("H1 second difference of sin(3x) on a 32-point ring = rate * sin(3x), rate -(4/h^2) sin^2(3h/2)",
      max(abs(lap[i] - heat_lift(q, h) * u[i]) for i in range(32)) < 1e-9)
def heat_err(n):
    hh = 2 * math.pi / n
    kk = hh                      # time step with the space step
    steps = round(0.5 / kk)
    lamq = heat_lift(q, hh)
    amp = symmetric(lamq, kk) ** steps
    return abs(amp - math.exp(-q * q * steps * kk))
e1, e2 = heat_err(64), heat_err(128)
check("H2 symmetric steps solve the heat equation: halving h and k cuts the error at t = 0.5 by ~4 "
      "(%.1e -> %.1e)" % (e1, e2), 3.3 < e1 / e2 < 4.7)
hh = 2 * math.pi / 32
top = heat_lift(16, hh)            # the fastest mode, -4/h^2
check("H3a explicit step at k = h^2/4 puts the top mode's lift on the wall: m = 0, the step erases it",
      abs(forward(top, hh ** 2 / 4)) < 1e-12)
check("H3b at k = h^2/2 the lift is -1 (the mirror); past it |m| > 1 and the run blows up",
      abs(forward(top, hh ** 2 / 2) + 1) < 1e-12 and abs(forward(top, 0.6 * hh ** 2)) > 1)
check("H3c the symmetric step never reaches the wall for any decay rate or step (|m| < 1, m != 0 except kλ = -2)",
      all(0 < abs(symmetric(-r, 1.0)) < 1 for r in (0.1, 1, 1.9, 2.1, 10, 1e6)))
# Kovalevskaya: the time jet of heat with u0 = 1/(1+x^2) has zero radius at k = 0
J = 12
xj = Jet([Fr(0), Fr(1)] + [Fr(0)] * (2 * J - 1), 0)
u0 = (1 + xj * xj).inv()
spatial = u0.rungs()               # d^m u0 / dx^m at 0
time_rungs = [spatial[2 * j] for j in range(J + 1)]          # u_t = u_xx: d^j u/dt^j = d^2j u/dx^2j
check("H4a the toolkit's own inverse finds d^2j/dx^2j (1/(1+x^2)) at 0 = (-1)^j (2j)!",
      [int(x) for x in time_rungs] == [(-1) ** j * factorial(2 * j) for j in range(J + 1)])
coef = [abs(time_rungs[j] / factorial(j)) for j in range(J + 1)]
check("H4b ... so the time jet's Taylor coefficients (2j)!/j! grow without bound: radius 0 at k = 0 "
      "(Kovalevskaya 1874)", all(coef[j + 1] / coef[j] > j for j in range(1, J)))
check("H4c with a space step h > 0 the time rungs are bounded by (4/h^2)^j and the time jet converges",
      all(abs(heat_lift(m, hh)) <= 4 / hh ** 2 + 1e-9 for m in range(33)))

# --- W: the wave equation at the write speed ----------------------------------------------------
n_ = 40
delta = lambda j: [Fr(1) if i == j % n_ else Fr(0) for i in range(n_)]
half = lambda j1, j2: [(x + y) / 2 for x, y in zip(delta(j1), delta(j2))]
cells = [delta(20), half(19, 21)]          # d'Alembert's start: two half-bumps leaving cell 20
for _ in range(9):
    p, c_ = cells[-2], cells[-1]
    cells.append([c_[(i + 1) % n_] + c_[i - 1] - p[i] for i in range(n_)])   # leapfrog, k = h/c
# uses: write, flat   (the leapfrog is the self-writing log at k = 0, written inline; tools/law_coverage.py)
check("W1 wave equation, time step = space step / c: after 10 steps the leapfrog run is exactly "
      "d'Alembert's two half-bumps 10 cells out (the magic step; 4.4.20's write speed)",
      cells[-1] == half(10, 30))


# --- C: contest integrals (MIT Integration Bee 2013 qualifying round, problems as numbered there) ---
# One uniform move: the integral is the equation F' = f, so step jets across the interval.
check("C1 #4  int_1^11 (x^3 - 3x^2 + 3x - 1) dx = 2500: jets, exact", integrate(lambda x: x*x*x - 3*x*x + 3*x - 1, 1, 11, 16, 4) == 2500)
v = integrate(lambda x: sin(x) ** 2 * cos(x) ** 2, 0, math.pi, 16, 16)
check("C2 #11 int_0^pi sin^2 cos^2 = pi/8: jets, to 1e-12 (no double-angle identity needed)", abs(v - math.pi / 8) < 1e-12)
e8 = abs(integrate(lambda x: sqrt(12 - 3 * x * x), 0, 2, 16, 8) - math.pi * math.sqrt(3))
e32 = abs(integrate(lambda x: sqrt(12 - 3 * x * x), 0, 2, 16, 32) - math.pi * math.sqrt(3))
check("C3 #5  int_0^2 sqrt(12 - 3x^2) = pi sqrt3: jets crawl (errors %.0e, %.0e): the curve stands up at x = 2, "
      "where a jet has no rate; the textbook's circle (trig substitution) is exact" % (e8, e32),
      1e-4 < e32 < e8 < 1e-2)
v = integrate(lambda x: exp(-x), -1, 0, 16, 4) + integrate(lambda x: exp(x), 0, 3, 16, 8)
check("C4 #2  int_-1^3 e^|x| = e^3 + e - 2: exact only after splitting by hand at the kink x = 0",
      abs(v - (math.e ** 3 + math.e - 2)) < 1e-11)
try:
    integrate(lambda x: log(x), 0, 1)
    stuck = False
except (ValueError, ZeroDivisionError):
    stuck = True
v = integrate(lambda u: -1 * u * exp(-u), 0, 40, 16, 80)          # x = e^-u
check("C5 #9  int_0^1 log x = -1: a jet can't start at x = 0 (log's wall); after the change x = e^(-u) it is exact",
      stuck and abs(v + 1) < 1e-12)
try:
    integrate(lambda x: math.pi * sin(math.pi * sqrt(x)) / sqrt(x), 0, 441)
    stuck = False
except (ValueError, ZeroDivisionError):
    stuck = True
v = integrate(lambda u: 2 * math.pi * sin(math.pi * u), 0, 21, 16, 42)   # x = u^2, dx = 2u du
check("C6 #12 int_0^441 pi sin(pi sqrt x)/sqrt x = 4: stuck at x = 0 until the change x = u^2; then exact",
      stuck and abs(v - 4) < 1e-10)
v = sum(integrate(lambda x, i=i: (x - i) * (x - i), i, i + 1, 4, 1) for i in range(256))
check("C7 #14 int_0^256 (x - floor x)^2 = 256/3: exact only after splitting at every jump", abs(v - 256 / 3) < 1e-9)
# checking an answer is uniform: D(answer) must equal the integrand in every rung
def agrees(F, f, x0, n=10):
    x = Jet.var(n, 0, x0)
    return all(abs(p - q) < 1e-8 for p, q in zip(D(F(x)).c, lower(f(x), n - 1).c))
pairs = [
    ("#3",  lambda x: sin(x) / log(x), lambda x: (log(x) * cos(x) - sin(x) / x) / (log(x) * log(x)), 2.5),
    ("#13", lambda x: -1 * x + sin(x) / cos(x), lambda x: (sin(x) / cos(x)) ** 2, 0.7),
    ("#17", lambda x: x * log(x) * log(x), lambda x: 2 * log(x) + log(x) * log(x), 1.7),
    ("#18", lambda x: x * x / 2 - log(x * x + 1) / 2, lambda x: x ** 3 / (1 + x * x), 0.4),
    ("#19", lambda x: -1 * atan(1 - x), lambda x: (2 - 2 * x + x * x).inv(), 3.1),
]
check("C8 checking a printed answer is one move for every problem: D(answer) = integrand in all 10 rungs "
      "(#3, #13, #17, #18, #19)", all(agrees(F, f, x0) for _, F, f, x0 in pairs))
# the Gaussian: square it, turn to polar
g = integrate(lambda x: exp(-1 * x * x), -7, 7, 16, 56)
check("C9a int e^(-x^2) dx = sqrt(pi): jets get the number directly, to 1e-12 (but not why it is sqrt(pi))",
      abs(g - math.sqrt(math.pi)) < 1e-12)
r0, th0 = 1.3, 0.6
rj, tj = Jet.var(4, 0, r0), Jet.var(4, 0, th0)
dxdr, dydr = D(Jet.const(math.cos(th0), 4, 0) * rj).c[0], D(Jet.const(math.sin(th0), 4, 0) * rj).c[0]
dxdt, dydt = D(r0 * cos(tj)).c[0], D(r0 * sin(tj)).c[0]
check("C9b the polar move's stretch (Jacobian) read off the rate rungs: dx dy = r dr dtheta",
      abs(dxdr * dydt - dxdt * dydr - r0) < 1e-12)
half = integrate(lambda r: r * exp(-1 * r * r), 0, 7, 16, 28)
check("C9c in polar the radial part is 1/2 and the turn is 2pi, so I^2 = pi: e^-x^2 e^-y^2 = e^-(x^2+y^2) is the law's "
      "lift (adding inside, multiplying outside)", abs(half - 0.5) < 1e-12 and abs(2 * math.pi * half - g * g) < 1e-11)


# --- R: related rates, a cone-shaped tank filling (Stewart's classic: radius 2 m, height 4 m, 2 m^3/min) ---
Q = Fr(2)
area = lambda h: math.pi * h * h / 4               # the water's surface: the plane slicing the cone, radius h/2
hj = solve(lambda t, h: Q / (math.pi * h * h / 4), Fr(3), 4, 0)
check("R1 related rates as an equation: h' = Q / (area of the slice); at depth 3 m the rate rung is 8/(9 pi) m/min",
      abs(hj.rungs()[1] - 8 / (9 * math.pi)) < 1e-12)
t3 = math.pi * 27 / 24                              # exact: V = pi h^3 / 12 = Q t, so h = (24 t / pi)^(1/3)
exact = lambda t: (24 * t / math.pi) ** (1 / 3)
dd = 1e-3
h2 = (exact(t3 + dd) - 2 * exact(t3) + exact(t3 - dd)) / dd ** 2
check("R2 the next rung, the level's slowing, matches the exact h(t) = (24t/pi)^(1/3): %.5f" % hj.rungs()[2],
      abs(hj.rungs()[2] - h2) < 1e-5)
try:
    solve(lambda t, h: Q / (math.pi * h * h / 4), Fr(0), 3, 0)
    stuck = False
except ZeroDivisionError:
    stuck = True
full = integrate(lambda h: area(h) / 2, 0, 4, 8, 2)   # dt/dh = area/Q, from empty to full
check("R3 at the empty start the slice has no area, the jet's sample is on the wall (infinite rate); turned round, "
      "t as a function of h, the time to fill is 8pi/3 = %.4f min" % full, stuck and abs(full - 8 * math.pi / 3) < 1e-12)


# --- P: the three simplest PDEs, each against its known solution ----------------------------------
import numpy as np
# transport u_t + c u_x = 0: a shape slides along unchanged
M = 50
shape = [Fr(max(0, 5 - abs(i - 10))) for i in range(M)]          # a tent
def upwind(u, nu):
    return [u[i] - nu * (u[i] - u[i - 1]) for i in range(M)]
u1 = shape
for _ in range(20):
    u1 = upwind(u1, Fr(1))
check("P1a transport, time step = space step / c: after 20 steps the tent has slid 20 cells, exactly unchanged",
      u1 == shape[-20:] + shape[:-20])
u2 = shape
for _ in range(40):
    u2 = upwind(u2, Fr(1, 2))
check("P1b at half that step it slides but smears (peak %.2f of 5): the step's lift per wiggle has |m| < 1"
      % float(max(u2)), max(u2) < 4 and sum(u2) == sum(shape))
# heat u_t = u_xx: a hot spot spreads as the heat kernel
Nh, L = 128, 20.0
hx = L / Nh
x = (np.arange(Nh) - Nh / 2) * hx
s0 = 0.5
u0 = np.exp(-x ** 2 / (4 * s0)) / np.sqrt(4 * np.pi * s0)       # the kernel at time s0
qm = 2 * np.pi * np.fft.fftfreq(Nh, d=hx)
lam_q = -(4 / hx ** 2) * np.sin(qm * hx / 2) ** 2                 # each wiggle's rate, from the space jet
kt, T1 = 0.01, 1.0
mlift = (1 + kt * lam_q / 2) / (1 - kt * lam_q / 2)               # symmetric step's lift per wiggle
# uses: lift   (written inline with numpy; tools/law_coverage.py)
uT = np.real(np.fft.ifft(np.fft.fft(u0) * mlift ** round(T1 / kt)))
exact_T = np.exp(-x ** 2 / (4 * (s0 + T1))) / np.sqrt(4 * np.pi * (s0 + T1))
check("P2 heat: a hot spot (kernel at t = 0.5) stepped to t = 1.5 matches the heat kernel to %.0e, and keeps its heat"
      % np.max(np.abs(uT - exact_T)), np.max(np.abs(uT - exact_T)) < 1e-3 and abs(uT.sum() - u0.sum()) < 1e-12)
# wave u_tt = c^2 u_xx: a plucked string with fixed ends
Ms = 40
pluck = [Fr(i, 10) if i <= 10 else Fr(Ms - i, 30) for i in range(Ms + 1)]   # plucked at a quarter of the way
def ext(i):                                                       # odd, 2Ms-periodic extension (fixed ends)
    i %= 2 * Ms
    return pluck[i] if i <= Ms else -pluck[2 * Ms - i]
prev = pluck[:]
now = [(ext(i - 1) + ext(i + 1)) / 2 for i in range(Ms + 1)]      # released from rest
now[0] = now[Ms] = Fr(0)
for n in range(2, 31):
    nxt = [Fr(0)] + [now[i + 1] + now[i - 1] - prev[i] for i in range(1, Ms)] + [Fr(0)]
    prev, now = now, nxt
# uses: write, flat   (the self-writing log at k = 0 again, with fixed ends)
dalem = [(ext(i - 30) + ext(i + 30)) / 2 for i in range(Ms + 1)]
check("P3 wave: a string plucked a quarter of the way along, stepped 30 times at the write speed, is exactly "
      "d'Alembert's two half-shapes reflected off the fixed ends (4.4.20's self-writing log)", now == dalem)

print("%d pass, %d fail" % (passed, failed))
if failed:
    raise SystemExit(1)
