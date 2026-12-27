"""4.4.29.22 Twist and writhe: when does a twisted rope have to coil? One-time run (not CI).
The picture (Dec 1, 2026): yarn twist and writhe, Lk = Tw + Wr; a stiff coil and a loose coil; a black hole
as a tangle reeling in slack. The whirl page (4.4.29.19) settled that the rope's charge is the linking count Lk, which no
whirl or sync can change, while twist Tw and writhe Wr trade. Since Dec 1, 2026, each point carries a whole frame
(axiom 2), so a rope's twist is its frames turning about the rope, and its bending is its frames turning across it.

Rule-it-out tests, written before the runs:
  Y1  Frame sync charges for the turn between neighbouring frames. If it has no preferred axis (only the turn's size
      counts), bending and twist must cost the same per unit (B = C). Rule-it-out: compute both ways along a ribbon with
      bending and twist; if they differ, the frame-sync rope has a free stiffness ratio and the next test can't be sharp.
  Y2  A closed rope with held turn Lk, bending and twist both from frame sync, stays a flat ring only while twisting it
      costs less than coiling it. Rule-it-out: the threshold must be Michell's (1889) sqrt(3)*B/C, sqrt(3) for B = C, to
      1%; and with B/C changed by hand it must move, or the test can't tell.
  Y3  Then a held turn of 1 must stay a flat ring and 2 or more must coil (writhe), with Tw + Wr = Lk throughout.
"""
import json, numpy as np
out, res = [], {}
def say(s): print(s); out.append(s)

N = 1200
t = np.linspace(0, 2*np.pi, N, endpoint=False)

# ---------------- Y1: frame sync's cost for bending and twist ----------------
def rotlog(Rm):                       # axis-angle vector of a rotation matrix
    c = np.clip((np.trace(Rm) - 1)/2, -1, 1); th = np.arccos(c)
    w = np.array([Rm[2,1]-Rm[1,2], Rm[0,2]-Rm[2,0], Rm[1,0]-Rm[0,1]])
    return w*th/(2*np.sin(th)) if th > 1e-12 else w/2
def frames_helix(kap, tau, extra, n=4000, L=1.0):
    # a helix with curvature kap and torsion tau, framed by its Frenet frame turned by 'extra' radians per unit length
    s = np.linspace(0, L, n); h = s[1] - s[0]
    A = np.sqrt(kap**2 + tau**2); r = kap/A**2; c = tau/A**2
    T = np.stack([-r*A*np.sin(A*s), r*A*np.cos(A*s), c*A*np.ones_like(s)], 1)
    Nn = np.stack([-np.cos(A*s), -np.sin(A*s), 0*s], 1)
    Bn = np.cross(T, Nn)
    ph = extra*s
    U = np.cos(ph)[:, None]*Nn + np.sin(ph)[:, None]*Bn; V = np.cross(T, U)
    F = np.stack([T, U, V], 2)                     # columns: tangent and two rulers
    cost = sum(np.sum(rotlog(F[i].T @ F[i+1])**2)/h for i in range(n-1))
    return cost, (kap**2 + (tau + extra)**2)*L    # isotropic frame-sync cost vs bending^2 + twist^2
y1 = []
for kap, tau, ex in [(1.0, 0.0, 0.0), (0.0, 2.0, 0.0), (1.5, 0.7, 0.0), (0.8, -0.3, 1.1), (2.0, 1.0, -2.5)]:
    c, bc = frames_helix(kap, tau, ex)
    y1.append(dict(kappa=kap, torsion=tau, extra_twist=ex, frame_cost=float(c), bend2_plus_twist2=float(bc)))
    say(f"Y1  bending {kap}, twist {tau + ex}: isotropic frame-sync cost {c:.5f}, bending^2 + twist^2 {bc:.5f}")
ok1 = all(abs(d['frame_cost'] - d['bend2_plus_twist2']) < 2e-3*max(1, d['bend2_plus_twist2']) for d in y1)
say(f"Y1  {'PASS' if ok1 else 'FAIL'}: a frame-sync cost with no preferred axis charges bending and twist alike, B = C. "
    "Bending is the frames turning across the rope, twist is them turning about it, and only the size of the turn counts.")
res['Y1'] = y1

# ---------------- Y2: Michell's threshold from the frame-sync rope ----------------
def curve(a, b):
    r = np.stack([(1 + b*np.cos(2*t))*np.cos(t), (1 + b*np.cos(2*t))*np.sin(t), a*np.sin(2*t)], 1)
    d = np.roll(r, -1, 0) - r; L = np.linalg.norm(d, axis=1).sum()
    return r*2*np.pi/L                 # the rope doesn't stretch: length kept at 2 pi
def writhe(r):
    d = np.roll(r, -1, 0) - r; m = r + d/2
    D = m[:, None, :] - m[None, :, :]; dist = np.linalg.norm(D, axis=2); np.fill_diagonal(dist, np.inf)
    cr = np.cross(d[:, None, :], d[None, :, :])
    return (np.einsum('ijk,ijk->ij', cr, D)/dist**3).sum()/(4*np.pi)
def bend(r):
    d = np.roll(r, -1, 0) - r; ds = np.linalg.norm(d, axis=1); T = d/ds[:, None]
    ang = np.arccos(np.clip((T*np.roll(T, -1, 0)).sum(1), -1, 1)); dsm = (ds + np.roll(ds, -1))/2
    return (ang**2/dsm).sum()
def energy(a, b, Lk, BC=1.0):
    r = curve(a, b); Wr = writhe(r); Tw = Lk - Wr        # Calugareanu: the held turn splits into twist + writhe
    return 0.5*BC*bend(r) + 0.5*(2*np.pi*Tw)**2/(2*np.pi), Tw, Wr
def soft(Lk, BC=1.0, e=0.04):          # the softest way to leave the flat ring (second-order energy, per e^2)
    E0 = energy(0, 0, Lk, BC)[0]
    Eaa = energy(e, 0, Lk, BC)[0] - E0; Ebb = energy(0, e, Lk, BC)[0] - E0
    Eab = energy(e/np.sqrt(2), e/np.sqrt(2), Lk, BC)[0] - E0
    Q = np.array([[Eaa, Eab - (Eaa + Ebb)/2], [Eab - (Eaa + Ebb)/2, Ebb]])/e**2
    return np.linalg.eigvalsh(Q)[0]
def threshold(BC):
    lo, hi = 1.0*BC, 2.5*BC
    for _ in range(30):
        mid = (lo + hi)/2
        lo, hi = (mid, hi) if soft(mid, BC) > 0 else (lo, mid)
    return (lo + hi)/2
y2 = {}
for BC in [1.0, 1.3, 0.8]:
    th = float(threshold(BC)); y2[str(BC)] = th
    say(f"Y2  bending/twist stiffness B/C = {BC}: the flat ring gives way at Lk = {th:.4f}; Michell: sqrt(3)*B/C = {np.sqrt(3)*BC:.4f}")
ok2 = all(abs(y2[k]/(np.sqrt(3)*float(k)) - 1) < 0.01 for k in y2)
say(f"Y2  {'PASS' if ok2 else 'FAIL'}: the frame-sync rope reproduces Michell's threshold, and it moves with B/C, so the test "
    "can tell. With B = C from frame sync, a flat ring holds a held turn up to sqrt(3) = 1.732 and no further.")
res['Y2'] = y2
res['Y2_sweep'] = [dict(Lk=float(L), softest=float(soft(L))) for L in np.linspace(0.5, 3.0, 26)]
say("Y2  the flat ring's softest way out, per unit amplitude squared, against the held turn: " +
    ", ".join(f"{d['Lk']:.1f}: {d['softest']:+.2f}" for d in res['Y2_sweep'][::5]))

# ---------------- Y3: which held turns stay flat ----------------
def closest(r):                         # nearest approach of rope pieces far apart along it (no self-crossing)
    D = np.linalg.norm(r[:, None, :] - r[None, :, :], axis=2)
    i, j = np.indices(D.shape); far = np.minimum(abs(i - j), N - abs(i - j)) > N//8
    return D[far].min()
t = np.linspace(0, 2*np.pi, 600, endpoint=False); N = 600      # a coarser rope for the shape search
grid_a = np.linspace(0, 0.5, 11); grid_b = np.linspace(-0.5, 0.5, 21)
y3 = {}
for Lk in [1, 2, 3]:
    E0 = energy(0, 0, Lk)[0]; best = (E0, 0.0, 0.0)
    for a in grid_a:
        for b in grid_b:
            if a == 0 and b == 0: continue
            if closest(curve(a, b)) < 0.15: continue
            E = energy(a, b, Lk)[0]
            if E < best[0]: best = (E, a, b)
    E, a, b = best; _, Tw, Wr = energy(a, b, Lk)
    y3[Lk] = dict(E_flat=float(E0), E_best=float(E), a=float(a), b=float(b), Tw=float(Tw), Wr=float(Wr))
    shape = 'stays a flat ring' if a == 0 and b == 0 else f'coils (out of plane {a:.2f}, in plane {b:.2f})'
    say(f"Y3  held turn {Lk}: {shape}; energy {E0:.3f} -> {E:.3f}; twist {Tw:.3f} + writhe {Wr:.3f} = {Tw + Wr:.3f}")
ok3 = y3[1]['a'] == 0 and y3[1]['b'] == 0 and y3[2]['E_best'] < y3[2]['E_flat'] and y3[3]['E_best'] < y3[3]['E_flat']
say(f"Y3  {'PASS' if ok3 else 'FAIL'}: a held turn of 1 stays a flat ring; 2 and 3 coil, trading twist for writhe at a fixed "
    "linking count. The shapes are the best within a two-number family (Michell's first mode), so the energies are upper "
    "bounds; the yes/no is exact because the flat ring is already unstable.")
res['Y3'] = {str(k): v for k, v in y3.items()}
res['ok'] = dict(Y1=bool(ok1), Y2=bool(ok2), Y3=bool(ok3))
open('checks_output.txt', 'w').write("\n".join(out) + "\n")
json.dump(res, open('results.json', 'w'), indent=1)
