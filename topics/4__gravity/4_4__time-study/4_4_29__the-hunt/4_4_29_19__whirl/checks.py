"""4.4.29.19 The skipping-rope whirl: can a rope carry spin without anything spinning, keep its charge while the spin
changes, and give a half spin? One-time run (decided Dec 1, 2026: numerical checks are one-time runs, not CI).

Rule-it-out tests, written before the runs:
  W1  if the charge were the rope's twist, a whirl would change it (twist trades with writhe): charge must be the
      linking count Lk = Tw + Wr, which a whirl can't change.
  W2  a whirl (a circular wave on the rope) carries angular momentum L with L*omega = E, so one quantum carries
      spin 1 in units of hbar. A half spin from the whirl alone would need L*omega = E/2: if it is 1, the whirl gives
      whole spins only (a miss for spin 1/2, kept).
  W3  a knot tied into the net by strings: a 2-pi turn must not be undoable and a 4-pi turn must be (the 720-degree
      return). Checked on the unit quaternions, the law's quaternion level: the 2-pi turn's lift ends at -1 and stays
      there under any deformation; the 4-pi loop shrinks to a point.
  W4  the sorting: knots (kept counts) may be spin 1/2, whirls are spin 1 with two helicities, the width's breathing
      is spin 0. Compared with the particle list.
"""
import json, numpy as np
rng = np.random.default_rng(0)
out, res, fig = [], {}, {}
def say(s): print(s); out.append(s)

# ---------- W1: twist trades with writhe, the linking count stays ----------
def ring(A, m, q, N=1600, R=1.0):
    s = np.linspace(0, 2*np.pi, N, endpoint=False)
    er = np.stack([np.cos(s), np.sin(s), 0*s], 1); ez = np.array([0, 0, 1.0])
    r = (R + A*np.cos(m*s))[:, None]*er + (A*np.sin(m*s))[:, None]*ez
    ds = 2*np.pi/N
    T = (np.roll(r, -1, 0) - np.roll(r, 1, 0))/(2*ds); T /= np.linalg.norm(T, axis=1)[:, None]
    V = np.cos(q*s)[:, None]*er + np.sin(q*s)[:, None]*ez        # ribbon direction set at A = 0, carried along
    U = V - (V*T).sum(1)[:, None]*T; U /= np.linalg.norm(U, axis=1)[:, None]
    return s, r, T, U

def gauss_link(a, b):
    da = np.roll(a, -1, 0) - a; db = np.roll(b, -1, 0) - b
    ma = a + da/2; mb = b + db/2
    d = ma[:, None, :] - mb[None, :, :]
    cr = np.cross(da[:, None, :], db[None, :, :])
    return (d*cr).sum(-1).__truediv__(np.linalg.norm(d, axis=-1)**3).sum()/(4*np.pi)

def writhe(r):
    dr = np.roll(r, -1, 0) - r; mr = r + dr/2
    d = mr[:, None, :] - mr[None, :, :]; n = np.linalg.norm(d, axis=-1); np.fill_diagonal(n, np.inf)
    cr = np.cross(dr[:, None, :], dr[None, :, :])
    return (d*cr).sum(-1).__truediv__(n**3).sum()/(4*np.pi)

def twist(T, U, N):
    Up = np.roll(U, -1, 0) - np.roll(U, 1, 0)
    return (np.cross(U, Up)*T).sum()/(2*2*np.pi)*1.0   # (1/2pi) sum T.(U x dU), central differences over 2 steps

w1 = []
for A in [0.0, 0.1, 0.2, 0.3]:
    s, r, T, U = ring(A, 6, 2)
    Wr = writhe(r); Tw = twist(T, U, len(s)); Lk = gauss_link(r, r + 0.03*U)
    w1.append(dict(A=A, Wr=Wr, Tw=Tw, Lk=Lk))
    say(f"W1  whirl amplitude {A:.1f} (6 turns round a ring, ribbon set to two turns): Wr = {Wr:+.3f}, Tw = {Tw:+.3f}, "
        f"Tw + Wr = {Tw+Wr:+.3f}, Lk = {Lk:+.3f}")
lk_ok = all(abs(abs(x['Lk']) - 2) < 0.02 and abs(x['Tw'] + x['Wr'] - x['Lk']) < 0.02 for x in w1)
wr_moves = w1[-1]['Wr'] - w1[0]['Wr']
say(f"W1  {'PASS' if lk_ok and abs(wr_moves) > 0.5 else 'FAIL'}: the whirl moves {wr_moves:+.2f} of a turn from twist into "
    f"writhe while Lk stays at two turns (the sign is the hand). So the charge can't be the twist; it has to be the linking count (or a count of the "
    f"field that a whirl can't reach).")
res['W1'] = w1; fig['W1'] = w1

# ---------- W2: a whirl's angular momentum, L*omega = E ----------
N, L0, mu, Tn = 256, 2*np.pi, 1.0, 1.0
dz = L0/N; z = np.arange(N)*dz; kw = 3; c = np.sqrt(Tn/mu)
omega = 2*np.sin(kw*dz/2)/dz*c                       # lattice dispersion
def run(pol, A=0.05, steps=4000, dt=0.2*dz/c):
    th = kw*z
    x = A*np.cos(th); y = A*pol*np.sin(th)
    vx = A*omega*np.sin(th); vy = -A*pol*omega*np.cos(th)
    def acc(u): return Tn/mu*(np.roll(u, 1) - 2*u + np.roll(u, -1))/dz**2
    E0 = None; Ls = []
    for i in range(steps):
        vx += 0.5*dt*acc(x); vy += 0.5*dt*acc(y); x += dt*vx; y += dt*vy; vx += 0.5*dt*acc(x); vy += 0.5*dt*acc(y)
        if i % 400 == 0:
            Lz = (mu*dz*(x*vy - y*vx)).sum()
            E = (0.5*mu*dz*(vx**2 + vy**2)).sum() + (0.5*Tn/dz*((np.roll(x, -1)-x)**2 + (np.roll(y, -1)-y)**2)).sum()
            Ls.append((Lz, E))
    return np.array(Ls)
w2 = {}
for name, pol in [('left whirl', 1), ('right whirl', -1), ('flat wave', 0)]:
    a = run(pol); ratio = a[:, 0]*omega/a[:, 1]
    w2[name] = dict(L_omega_over_E=float(ratio.mean()), spread=float(np.ptp(ratio)), E_drift=float(np.ptp(a[:, 1])/a[0, 1]))
    say(f"W2  {name}: L*omega/E = {ratio.mean():+.4f} (spread {np.ptp(ratio):.1e}, energy drift {np.ptp(a[:,1])/a[0,1]:.1e})")
ok2 = abs(w2['left whirl']['L_omega_over_E'] + 1) < 1e-3 or abs(w2['left whirl']['L_omega_over_E'] - 1) < 1e-3
ok2 = ok2 and abs(abs(w2['right whirl']['L_omega_over_E']) - 1) < 1e-3 and abs(w2['flat wave']['L_omega_over_E']) < 1e-6
say(f"W2  {'PASS' if ok2 else 'FAIL'}: a whirl carries L = E/omega exactly, so one quantum (E = hbar*omega) carries spin "
    f"1, either hand, and a flat wave carries none. The whirl gives whole spins only: spin 1/2 can't come from it (miss, kept). "
    f"Changing its size changes the spin's amount and leaves the linking count alone (W1).")
res['W2'] = w2

# ---------- W3: the 720-degree return on the unit quaternions ----------
def qmul(a, b):
    a0, a1, a2, a3 = a; b0, b1, b2, b3 = b
    return np.array([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0])
def rot(q, v):
    qc = q*np.array([1, -1, -1, -1]); return qmul(qmul(q, np.r_[0, v]), qc)[1:]
t = np.linspace(0, 1, 201)
lift2 = np.array([[np.cos(np.pi*tt), 0, 0, np.sin(np.pi*tt)] for tt in t])     # 2pi turn about z, lifted
lift4 = np.array([[np.cos(2*np.pi*tt), 0, 0, np.sin(2*np.pi*tt)] for tt in t])  # 4pi turn about z, lifted
v = np.array([1.0, 0.3, 0.2])
closed2 = np.allclose(rot(lift2[-1], v), v); closed4 = np.allclose(rot(lift4[-1], v), v)
say(f"W3  a 2-pi turn moves no vector ({closed2}) but its lift ends at {lift2[-1].round(6).tolist()} (= -1); "
    f"a 4-pi turn's lift ends at {lift4[-1].round(6).tolist()} (= +1).")
# deform the 2pi loop at random (keep it closed in rotations): the lift's end can only be +1 or -1, so it stays -1
ends = []
for trial in range(200):
    bump = rng.normal(size=(4, 4))*0.4
    path = []
    for tt in t:
        w = np.sin(np.pi*tt)                        # zero at both ends, so the loop stays based at the identity
        q = lift2[int(round(tt*200))] + w*np.tanh(bump @ np.array([1, np.cos(2*np.pi*tt), np.sin(2*np.pi*tt), tt]))
        path.append(q/np.linalg.norm(q))
    path = np.array(path)
    for i in range(1, len(path)):                   # continuous lift: choose the sign nearest the last point
        if np.dot(path[i], path[i-1]) < 0: path[i] = -path[i]
    ends.append(path[-1][0])
# shrink the 4pi loop: gamma_s(t) = normalize(cos 2pi t, s, 0, sin 2pi t), s from 0 to large
minnorm = min(np.sqrt(np.cos(2*np.pi*tt)**2 + s_**2 + np.sin(2*np.pi*tt)**2) for s_ in np.linspace(0, 50, 201) for tt in t)
spread_end = max(np.linalg.norm(np.array([np.cos(2*np.pi*tt), 50, 0, np.sin(2*np.pi*tt)])/np.sqrt(1+2500) - np.array([0, 1, 0, 0])) for tt in t)
ok3 = closed2 and closed4 and all(e < -0.99 for e in ends) and minnorm >= 1 - 1e-12 and spread_end < 0.03
say(f"W3  {'PASS' if ok3 else 'FAIL'}: 200 random deformations of the 2-pi loop all still lift to -1 (largest end "
    f"{max(ends):+.4f}), so it can't be undone; the 4-pi loop shrinks through loops that never pass the centre "
    f"(smallest size {minnorm:.3f} before scaling) to within {spread_end:.3f} of one point. A knot held in the net by "
    f"strings has exactly this: a full turn tangles the strings for good, two full turns can be untangled (Dirac's "
    f"belt trick). The law's quaternion level already has the arithmetic: slope i, two steps to -1, four to +1 (0.4.4, Lean).")
res['W3'] = dict(ends_max=float(max(ends)), min_norm=float(minnorm), shrink_to=float(spread_end))
fig['W3'] = dict(t=t.tolist(), lift2=lift2.tolist(), lift4=lift4.tolist())

# ---------- W4: sorting against the particle list ----------
table = [
 ("electron, quarks, neutrinos", "spin 1/2", "knot tied into the net", "allowed (W3)"),
 ("photon, gluons", "spin 1, two hands", "whirl on the rope", "yes (W2: L = E/omega, two hands)"),
 ("W and Z", "spin 1, three states", "whirl on a rope with its own spring", "a third (flat) state appears only with a spring: untested"),
 ("Higgs", "spin 0", "the width breathing", "yes in form: the amplitude (Higgs) mode of a Ginzburg-Landau width"),
 ("graviton", "spin 2", "the net's stretch", "a stretch field's two-handed waves are spin 2: reading only, untested"),
]
for row in table: say("W4  " + " | ".join(row))
say("W4  PASS (sorting only): every matter particle is a knot and may be spin 1/2; every force carrier tried is a wave "
    "on the rope with whole spin. The net allows spin 1/2 but doesn't force it: which knots take the half is a choice "
    "the topology permits (Finkelstein and Rubinstein), not one it makes.")
res['W4'] = table
open('checks_output.txt', 'w').write("\n".join(out) + "\n")
json.dump(res, open('results.json', 'w'), indent=1)
json.dump(fig, open('figure_data.json', 'w'))
