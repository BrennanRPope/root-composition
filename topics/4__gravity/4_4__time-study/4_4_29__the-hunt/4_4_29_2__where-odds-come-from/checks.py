"""4.4.29.2 Where quantum probability comes from: the pilot-wave picture, checked.

P1  Two slits: start a crowd of particles spread like |psi|^2 and steer each one along the probability
    current (velocity = current / density, hbar = m = 1). They land spread exactly like |psi|^2 later:
    the odds are where each one started.
P2  Same steering, wrong start: begin uniform in a box whose wave has 16 modes. The same flow mixes the
    crowd until it spreads like |psi|^2 (Valentini's relaxation); the coarse information gap H falls and
    the coarse entropy rises. Odds and information come from one root: not knowing where it started.
P3  The steering velocity is the earlier page's pull: in a two-reading system it reproduces
    W|a||b| sin(phase gap) as the flow of odds.
P4  the link to the dials of the operation: at k = i the lift u = 1 + k a turns the law
    into multiplication, so along one path widths multiply and angles add. Odds are the width squared and
    information log(1/p) is minus twice the log of the width, so it adds step by step. The Bloch precession
    helix is a different coil: its height carries the odds, its width 2|a||b| carries the size of the pull.
    Angles matter only when two arrows are added (interference), and there information does not simply add.
P5  The Bloch helix built from the law alone: each reading is one law element at k = i, composed with itself
    step after step. Each arrow turns at a fixed width; the gap between their angles climbs; the Bloch point
    keeps its height (the odds, set by the ratio of the two widths) and goes round: a helix along time.
    A step with width below one shrinks the arrow, and its information log(1/p) climbs by the same amount
    each step.
"""
import json, time
import numpy as np

rng = np.random.default_rng(2292)
results, passed = {}, []


def check(name, ok, detail):
    passed.append(bool(ok)); results[name] = {"pass": bool(ok), **detail}
    print(f"{name}: {'PASS' if ok else 'FAIL'}  {detail}")


# P1 two slits (free Gaussians at +-d), trajectories from the current
sig, d = 0.5, 2.0
def g(x, t, x0):
    a = 1 + 1j * t / (2 * sig ** 2)
    return (2 * np.pi * sig ** 2) ** -0.25 * a ** -0.5 * np.exp(-(x - x0) ** 2 / (4 * sig ** 2 * a))
def dg(x, t, x0):
    a = 1 + 1j * t / (2 * sig ** 2)
    return -(x - x0) / (2 * sig ** 2 * a) * g(x, t, x0)
def psi(x, t): return (g(x, t, d) + g(x, t, -d)) / np.sqrt(2 * (1 + np.exp(-d ** 2 / (2 * sig ** 2))))
def vel(x, t): return np.imag((dg(x, t, d) + dg(x, t, -d)) / (g(x, t, d) + g(x, t, -d)))
xs = np.linspace(-45, 45, 60001); dx = xs[1] - xs[0]
def cdf(t):
    p = abs(psi(xs, t)) ** 2; c = np.cumsum(p) * dx; return c / c[-1]
N1 = 300
u = (np.arange(N1) + 0.5) / N1
x = np.interp(u, cdf(0.0), xs)                    # start spread like |psi|^2
T1, n1 = 6.0, 6000; h = T1 / n1
traj = [x.copy()]
for s in range(n1):
    t = s * h
    k1 = vel(x, t); k2 = vel(x + h / 2 * k1, t + h / 2); k3 = vel(x + h / 2 * k2, t + h / 2); k4 = vel(x + h * k3, t + h)
    x = x + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
    if (s + 1) % 60 == 0: traj.append(x.copy())
u_end = np.interp(x, xs, cdf(T1))                 # where each landed, as a fraction of |psi(T)|^2
err1 = float(np.max(np.abs(u_end - u)))
order_kept = bool(np.all(np.diff(x) > 0))
check("P1 odds = where it started", err1 < 1e-3 and order_kept,
      {"max_quantile_error": err1, "paths_never_cross": order_kept, "particles": N1})

# P2 relaxation in a 2D box with 16 modes, from a uniform (wrong) start
modes = [(n, m) for n in range(1, 5) for m in range(1, 5)]
ph = rng.uniform(0, 2 * np.pi, len(modes)); c = np.exp(1j * ph) / np.sqrt(len(modes))
nn = np.array([p[0] for p in modes]); mm = np.array([p[1] for p in modes]); E = (nn ** 2 + mm ** 2) / 2
k = 2 / np.pi
def field(X, Y, t):
    cn = c * np.exp(-1j * E * t)
    sx, sy = np.sin(np.outer(X, nn)), np.sin(np.outer(Y, mm))
    cx, cy = np.cos(np.outer(X, nn)) * nn, np.cos(np.outer(Y, mm)) * mm
    P = k * (sx * sy) @ cn; Px = k * (cx * sy) @ cn; Py = k * (sx * cy) @ cn
    return P, Px, Py
def v2(X, Y, t):
    P, Px, Py = field(X, Y, t)
    P = np.where(abs(P) < 1e-9, 1e-9, P)
    return np.imag(Px / P), np.imag(Py / P)
G = 8; edges = np.linspace(0, np.pi, G + 1)
fine = np.linspace(0, np.pi, 8 * G + 1)[:-1] + np.pi / (16 * G)
FX, FY = np.meshgrid(fine, fine, indexing="ij")
def coarse_psi2(t):
    P, _, _ = field(FX.ravel(), FY.ravel(), t)
    q = (abs(P) ** 2).reshape(8 * G, 8 * G).reshape(G, 8, G, 8).mean(axis=(1, 3))
    return q / q.sum()
def coarse_rho(X, Y):
    hst, _, _ = np.histogram2d(X, Y, bins=[edges, edges]); return hst / hst.sum()
def Hbar(r, q):
    m_ = r > 0; return float(np.sum(r[m_] * np.log(r[m_] / q[m_])))
def Sbar(r):
    m_ = r > 0; return float(-np.sum(r[m_] * np.log(r[m_])))
N2 = 4000
X = rng.uniform(0.02, np.pi - 0.02, N2); Y = rng.uniform(0.02, np.pi - 0.02, N2)
X0, Y0 = X.copy(), Y.copy()
T2, n2 = 4 * np.pi, 1600; h2 = T2 / n2
times, Hs, Ss, Sq = [], [], [], []
t0 = time.time()
for s in range(n2 + 1):
    t = s * h2
    if s % 80 == 0:
        q = coarse_psi2(t); r = coarse_rho(X, Y)
        times.append(t); Hs.append(Hbar(r, q)); Ss.append(Sbar(r)); Sq.append(Sbar(q))
    if s == n2: break
    a1 = v2(X, Y, t); a2 = v2(X + h2 / 2 * a1[0], Y + h2 / 2 * a1[1], t + h2 / 2)
    a3 = v2(X + h2 / 2 * a2[0], Y + h2 / 2 * a2[1], t + h2 / 2); a4 = v2(X + h2 * a3[0], Y + h2 * a3[1], t + h2)
    X = np.clip(X + h2 / 6 * (a1[0] + 2 * a2[0] + 2 * a3[0] + a4[0]), 1e-6, np.pi - 1e-6)
    Y = np.clip(Y + h2 / 6 * (a1[1] + 2 * a2[1] + 2 * a3[1] + a4[1]), 1e-6, np.pi - 1e-6)
noise_floor = (G * G - 1) / (2 * N2)
check("P2 the same flow makes the odds and the information", Hs[-1] < 0.25 * Hs[0] and abs(Ss[-1] - Sq[-1]) < 0.06,
      {"H_start": Hs[0], "H_end": Hs[-1], "finite_crowd_floor": noise_floor,
       "coarse_entropy_start": Ss[0], "coarse_entropy_end": Ss[-1], "entropy_of_psi2_end": Sq[-1],
       "seconds": round(time.time() - t0, 1)})

# P3 the steering is the earlier page's pull: two readings a, b mixed at rate W
W = 0.8; a = 0.8 * np.exp(0.3j); b = 0.6 * np.exp(1.5j)
flow_formula = W * abs(a) * abs(b) * np.sin(np.angle(b) - np.angle(a))
Hm = 0.5 * W * np.array([[0, 1], [1, 0]]); psi0 = np.array([a, b])
dt = 1e-6
ev, U = np.linalg.eigh(Hm)
step = lambda s: U @ np.diag(np.exp(-1j * ev * s)) @ U.conj().T
flow_num = (abs((step(dt) @ psi0)[0]) ** 2 - abs((step(-dt) @ psi0)[0]) ** 2) / (2 * dt)
check("P3 steering = the pull of probability", abs(flow_num - flow_formula) < 1e-8,
      {"flow_formula": float(flow_formula), "flow_numeric": float(flow_num)})

# P4 the dials: width and angle
k = 1j
A = rng.normal(size=50) + 1j * rng.normal(size=50); B = rng.normal(size=50) + 1j * rng.normal(size=50)
lift = lambda a: 1 + k * a
comp_ = A + B + k * A * B
e_mult = float(np.max(abs(lift(comp_) - lift(A) * lift(B))))
e_width = float(np.max(abs(abs(lift(comp_)) - abs(lift(A)) * abs(lift(B)))))
e_angle = float(np.max(abs(np.angle(lift(comp_) / (lift(A) * lift(B))))))
steps_u = 0.95 * np.exp(1j * rng.uniform(0, 2 * np.pi, 12)) * rng.uniform(0.8, 1.0, 12)
p_path = abs(np.prod(steps_u)) ** 2
info_sum = float(np.sum(-2 * np.log(abs(steps_u))))
e_info = abs(info_sum - (-np.log(p_path)))
a, b = 0.8 * np.exp(0.3j), 0.6 * np.exp(1.5j)
y_bloch = 2 * (np.conj(a) * b).imag; z_bloch = abs(a) ** 2 - abs(b) ** 2; width_bloch = 2 * abs(a) * abs(b)
e_pull = abs(flow_formula - 0.5 * W * y_bloch)
om = 1.3; tt = np.linspace(0, 10, 200)
at, bt = a * np.exp(0.5j * om * tt), b * np.exp(-0.5j * om * tt)          # precession: H = (om/2) sigma_z
zt = abs(at) ** 2 - abs(bt) ** 2; gap_t = np.unwrap(np.angle(bt) - np.angle(at))
e_prec = float(np.max(abs(zt - z_bloch))) + abs((gap_t[-1] - gap_t[0]) / (tt[-1] - tt[0]) + om)
interf = abs(a + b) ** 2 - (abs(a) ** 2 + abs(b) ** 2) - 2 * abs(a) * abs(b) * np.cos(np.angle(b) - np.angle(a))
check("P4 the law's two dials: width (odds, information) and angle (interference)",
      e_mult < 1e-12 and e_width < 1e-12 and e_angle < 1e-12 and e_info < 1e-12 and e_pull < 1e-12 and e_prec < 1e-12 and abs(interf) < 1e-12,
      {"lift_multiplies_error": e_mult, "widths_multiply_error": e_width, "angles_add_error": e_angle,
       "information_adds_along_a_path_error": float(e_info), "pull_equals_half_W_times_bloch_y_error": float(e_pull),
       "precession_keeps_odds_error": float(e_prec), "bloch_width_2ab": float(width_bloch), "odds_from_height": float((1 + z_bloch) / 2),
       "interference_term_needs_angles_error": float(abs(interf))})

# P5 the Bloch helix from iterating the law at k = i
def law_k(x, y): return x + y + k * x * y
Ea, Eb, dt5 = 0.4, 1.7, 0.05
sa, sb = (np.exp(-1j * Ea * dt5) - 1) / k, (np.exp(-1j * Eb * dt5) - 1) / k     # one step of each reading
amp_a, amp_b = 0.8, 0.6                                                           # starting widths (odds 0.64, 0.36)
xa, xb = 0.0 + 0j, 0.0 + 0j
bloch = []
for n in range(400):
    ua, ub = amp_a * (1 + k * xa), amp_b * (1 + k * xb)
    zz = abs(ua) ** 2 - abs(ub) ** 2; ww = 2 * np.conj(ua) * ub
    bloch.append([ww.real, ww.imag, zz])
    xa, xb = law_k(xa, sa), law_k(xb, sb)
bloch = np.array(bloch)
e_iter = abs((1 + k * xa) - np.exp(-1j * Ea * dt5 * 400))
e_height = float(np.max(abs(bloch[:, 2] - (amp_a ** 2 - amp_b ** 2))))
az = np.unwrap(np.arctan2(bloch[:, 1], bloch[:, 0]))
rate = (az[-1] - az[0]) / (399 * dt5)
radius = float(np.mean(np.hypot(bloch[:, 0], bloch[:, 1])))
# a step that is not a pure turn: width 0.98 per step, information climbs by -2 ln 0.98 each step
sd = (0.98 * np.exp(-1j * 0.1) - 1) / k; xd = 0j; infos = []
for n in range(50):
    infos.append(-np.log(abs(1 + k * xd) ** 2)); xd = law_k(xd, sd)
e_inc = float(np.max(abs(np.diff(infos) - (-2 * np.log(0.98)))))
check("P5 the Bloch helix from the law's dials", e_iter < 1e-10 and e_height < 1e-12 and abs(rate - (Eb - Ea) * -1) < 1e-9
      and abs(radius - 2 * amp_a * amp_b) < 1e-12 and e_inc < 1e-12,
      {"iterate_equals_power_error": float(e_iter), "height_kept_error": e_height, "odds_reading_1": amp_a ** 2,
       "turn_rate": float(rate), "energy_gap": Eb - Ea, "coil_width": radius, "two_a_b": 2 * amp_a * amp_b,
       "information_step": float(-2 * np.log(0.98)), "information_step_error": e_inc})

json.dump({"P1_traj": np.array(traj)[:, ::3].round(4).tolist(), "P1_T": T1, "P1_dt_saved": 60 * h,
           "P2_times": times, "P2_H": Hs, "P2_S": Ss, "P2_S_psi2": Sq,
           "P2_start": [X0[:1500].round(4).tolist(), Y0[:1500].round(4).tolist()],
           "P2_end": [X[:1500].round(4).tolist(), Y[:1500].round(4).tolist()],
           "P2_psi2_end": coarse_psi2(T2).round(6).tolist(), "P5_bloch": bloch.round(6).tolist(), "P5_dt": dt5, "P5_info": [float(v) for v in infos], **results}, open("results.json", "w"))
print(f"{sum(passed)} of {len(passed)} checks pass")
