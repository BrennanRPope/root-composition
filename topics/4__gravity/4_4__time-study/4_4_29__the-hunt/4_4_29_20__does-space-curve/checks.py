"""4.4.29.20 Does space curve from the axioms alone? One-time run (decided Dec 1, 2026: numerical checks are one-time
runs, not CI). The question matters: does the curvature follow from the operation or not?

Rule-it-out tests, written before the runs:
  S1  anything the net does by moving its points (slack drawn in, springs, twists) is a displacement u, and the
      lengths it leaves are h_ij = d_i u_j + d_j u_i. If that ever has curvature, space curves from the net alone.
      Saint-Venant (1864) says it never does; checked on three displacement fields, against the metric GR needs
      (h = 2U delta), which must come out curved, falling as 1/r^3.
  S2  light bending and Mercury's turn, by exact geodesics (no PPN formulas), in three static metrics with U = M/r:
        clocks only (the axioms as they stand, 4.4.29.18):  A = exp(-2U), B = 1
        a reciprocal cell (candidate new axiom: a slow clock's cell is stretched by the same factor, rate x length = 1):
                                                            A = exp(-2U), B = exp(+2U)
        GR (Schwarzschild, isotropic coordinates):          A = ((1-U/2)/(1+U/2))^2, B = (1+U/2)^4
      ds^2 = -A dt^2 + B (dr^2 + r^2 dOmega^2). Pass for 'curvature falls out' only if clocks-only gives the full values.
  S3  what the candidate predicts beyond the two numbers: the shadow size (photon ring) against GR and the EHT, and the
      second-order light bending, where it and GR part ways.
"""
import json, numpy as np, mpmath as mp
out, res = [], {}
def say(s): print(s); out.append(s)

# ---------- S1: displacements leave space flat; GR's spatial metric is curved ----------
N, L = 40, 8.0
x = np.linspace(-L, L, N); d = x[1]-x[0]
X, Y, Z = np.meshgrid(x+0.37, x+0.21, x+0.13, indexing='ij')     # offset so no point sits on the centre
R = np.sqrt(X**2+Y**2+Z**2)
D = lambda f, a: np.gradient(f, d, axis=a)
def ricci(h):
    tr = h[0][0]+h[1][1]+h[2][2]
    Rm = [[None]*3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            s = sum(D(D(h[k][j], k), i) + D(D(h[k][i], k), j) for k in range(3))
            lap = sum(D(D(h[i][j], k), k) for k in range(3))
            Rm[i][j] = 0.5*(s - lap - D(D(tr, j), i))
    return Rm
def strain(u):
    return [[D(u[j], i) + D(u[i], j) for j in range(3)] for i in range(3)]
mask = (R > 3) & (np.abs(X) < L-1.5) & (np.abs(Y) < L-1.5) & (np.abs(Z) < L-1.5)
rng = np.random.default_rng(1)
fields = {
 'slack drawn in (centre of dilatation, u = A r/r^3)': [0.5*X/R**3, 0.5*Y/R**3, 0.5*Z/R**3],
 'a twist about z (u = w(r) z x r)': [-Y*np.exp(-R/3), X*np.exp(-R/3), 0*X],
 'a random smooth wobble': [sum(rng.normal()*np.sin(rng.normal()*X+rng.normal()*Y+rng.normal()*Z+rng.normal()) for _ in range(4)) for _ in range(3)],
}
s1 = {}
for name, u in fields.items():
    h = strain(u); Rm = ricci(h)
    size_h = max(np.abs(h[i][j][mask]).max() for i in range(3) for j in range(3))
    size_R = max(np.abs(Rm[i][j][mask]).max() for i in range(3) for j in range(3))
    s1[name] = dict(strain=float(size_h), curvature=float(size_R))
    say(f"S1  {name}: largest strain {size_h:.2e}, largest curvature {size_R:.1e}")
U = 1.0/R
hG = [[2*U if i == j else 0*U for j in range(3)] for i in range(3)]
RG = ricci(hG)
rr = R[mask]; Rxx = np.abs(RG[0][0][mask]); expect = None
# along the x axis compare with -d_i d_j U (outside the source): R_xx = -(3x^2 - r^2)/r^5
ax_pts = [(i, N//2, N//2) for i in range(N) if 3 < abs(x[i]+0.37) < L-1.5]
num = np.array([RG[0][0][p] for p in ax_pts]); rx = np.array([R[p] for p in ax_pts]); xx = np.array([X[p] for p in ax_pts])
ana = -(3*xx**2 - rx**2)/rx**5
slope = np.polyfit(np.log(rx), np.log(np.abs(num)), 1)[0]
say(f"S1  GR's space, h = 2U delta: curvature along the axis matches -d_i d_j U to {np.max(np.abs(num/ana-1)):.2f} "
    f"(grid), falls as r^{slope:.2f}; largest {np.abs(num).max():.2e}, against at most "
    f"{max(v['curvature'] for v in s1.values()):.1e} for every displacement.")
flat_ok = all(v['curvature'] < 1e-10 for v in s1.values()) and abs(slope+3) < 0.15
say(f"S1  {'PASS' if flat_ok else 'FAIL'} (rule-it-out, negative): every way the net can move its points leaves space flat "
    f"to rounding, because a displacement is only a relabelling of flat space. GR's space is curved, as 1/r^3 (tidal). "
    f"So slack, springs and twists can't supply the stretch; neither can the clocks, which touch only time.")
res['S1'] = dict(displacements=s1, gr_slope=float(slope), gr_largest=float(np.abs(num).max()))

# ---------- S2: exact geodesics in three metrics ----------
mp.mp.dps = 40
metrics = {
 'clocks only': (lambda U: mp.e**(-2*U), lambda U: mp.mpf(1)),
 'reciprocal cell': (lambda U: mp.e**(-2*U), lambda U: mp.e**(2*U)),
 'GR': (lambda U: ((1-U/2)/(1+U/2))**2, lambda U: (1+U/2)**4),
}
def deflection(A, B, eps):         # eps = M/r0, r0 the closest approach (isotropic)
    F = lambda u: (B(eps*u)/A(eps*u))/(B(eps)/A(eps))
    I = mp.quad(lambda uu: 1/mp.sqrt(F(uu) - uu**2), [0, 1])
    b = mp.sqrt(B(eps)/A(eps))/eps                       # impact parameter in units of M
    return 2*I - mp.pi, b
def precession(A, B, eps, e):      # eps = M/a, per orbit, radians
    r1, r2 = (1-e)/eps, (1+e)/eps                       # in units of M
    U1, U2 = 1/r1, 1/r2
    a11, a12 = 1/A(U1), -1/(B(U1)*r1**2); a21, a22 = 1/A(U2), -1/(B(U2)*r2**2)
    det = a11*a22 - a12*a21; E2 = (a22 - a12)/det; L2 = (a11 - a21)/det
    Lm = mp.sqrt(L2)
    def f(chi):
        r = (r1+r2)/2 - (r2-r1)/2*mp.cos(chi)
        Uu = 1/r; Ar, Br = A(Uu), B(Uu)
        val = (E2/Ar - 1 - L2/(Br*r**2))/Br
        return Lm/(Br*r**2)/mp.sqrt(abs(val)) * (r2-r1)/2*mp.sin(chi)   # val is 0 only at the turning points, where sin(chi) cancels it
    return 2*mp.quad(f, [0, mp.pi/2, mp.pi]) - 2*mp.pi
sun_limb = 4*1.32712440018e20/(299792458.0**2*6.957e8)*206264.806   # 4GM/(c^2 R) in arcsec = 1.7505
merc = 42.98                                                          # arcsec per century, GR
s2 = {}
eps = mp.mpf('1e-7')
for name, (A, B) in metrics.items():
    dfl, b = deflection(A, B, eps)
    ratio_b = float(dfl/(4/b))
    eM = mp.mpf('1e-6'); pr = precession(A, B, eM, mp.mpf('0.2056'))
    ratio_p = float(pr/(6*mp.pi*eM/(1-mp.mpf('0.2056')**2)))
    s2[name] = dict(bending_ratio=ratio_b, bending_arcsec=ratio_b*sun_limb, precession_ratio=ratio_p,
                    precession_arcsec_per_century=ratio_p*merc)
    say(f"S2  {name}: light at the Sun's edge bends {ratio_b*sun_limb:.3f}\" ({ratio_b:.4f} of 4M/b); Mercury turns "
        f"{ratio_p*merc:.2f}\" per century ({ratio_p:.4f} of GR's 6piM/a(1-e^2)).")
ok_neg = abs(s2['clocks only']['bending_ratio']-0.5) < 1e-3 and abs(s2['clocks only']['precession_ratio']-1/3) < 1e-3
ok_rec = abs(s2['reciprocal cell']['bending_ratio']-1) < 1e-3 and abs(s2['reciprocal cell']['precession_ratio']-1) < 1e-3
say(f"S2  {'PASS' if ok_neg else 'FAIL'} (rule-it-out, negative): the axioms as they stand give half the light bending "
    f"and a third of Mercury's turn. Curvature does not fall out.")
say(f"S2  {'PASS' if ok_rec else 'FAIL'}: one added rule, a slow clock's cell is stretched by the same factor "
    f"(rate x length = 1), gives the full 1.75\" and 42.98\" with no number tuned. Measured: 1.7512 +- 0.0016\" (VLBI, "
    f"Lambert and Le Poncin-Lafitte 2009, gamma within 2e-4), Mercury 42.98\"; Cassini pins gamma = 1 to 2e-5 (Bertotti et al. 2003).")
res['S2'] = s2

# ---------- S3: beyond the two numbers ----------
def ring(A, B):
    f = lambda r: r*mp.sqrt(B(1/r)/A(1/r))
    rc = mp.findroot(lambda r: mp.diff(f, r), (mp.mpf('0.6'), mp.mpf(10)), solver='illinois')   # f' changes sign once here
    return float(rc), float(f(rc))
s3 = {}
for name, (A, B) in metrics.items():
    rc, bc = ring(A, B); s3[name] = dict(photon_sphere=rc, b_crit=bc)
gr_b = s3['GR']['b_crit']
for name in metrics:
    say(f"S3  {name}: photon ring at r = {s3[name]['photon_sphere']:.3f} M (isotropic), shadow edge b = "
        f"{s3[name]['b_crit']:.4f} M, {100*(s3[name]['b_crit']/gr_b-1):+.1f}% against GR")
# second-order bending: alpha = 4M/b + c2*pi*(M/b)^2 + ...; fit c2 from two small eps
c2 = {}
for name, (A, B) in metrics.items():
    vals = []
    for e_ in [mp.mpf('1e-4'), mp.mpf('2e-4')]:
        dfl, b = deflection(A, B, e_); vals.append((1/b, dfl))
    d0, b0 = deflection(A, B, mp.mpf('1e-15')); c1 = d0*b0                 # first-order coefficient (4 for GR, 2 for clocks only)
    (m1, a1), (m2, a2) = vals
    e1_, e2_ = (a1-c1*m1)/(mp.pi*m1**2), (a2-c1*m2)/(mp.pi*m2**2)
    c = e1_ - (e2_-e1_)*m1/(m2-m1)                                          # linear extrapolation of the estimate to m -> 0
    c2[name] = float(c); res.setdefault('c1', {})[name] = float(c1)
    say(f"S3  {name}: bending = {float(c1):.4f} M/b + {c:.4f} pi (M/b)^2 + ...  (GR: 4 M/b + 15/4 pi (M/b)^2)")
res['S3'] = dict(ring=s3, c2=c2)
say(f"S3  The reciprocal cell agrees with GR to first order and parts from it after: shadow {100*(s3['reciprocal cell']['b_crit']/gr_b-1):+.1f}% "
    f"(EHT on Sgr A*: shadow within about 10% of GR, so not yet ruled out); no horizon (exp(-2U) never reaches 0: "
    f"the exponential metric, Yilmaz 1958; a wormhole, Boonserm et al. 2018); second-order bending c2 = {c2['reciprocal cell']:.2f} "
    f"against 3.75 (a gap of {(c2['reciprocal cell']-c2['GR'])*np.pi*(sun_limb/4/206264.806)**2*206264.806e6:.1f} micro-arcsec at the Sun's edge, against GR's whole second-order term of {c2['GR']*np.pi*(sun_limb/4/206264.806)**2*206264.806e6:.0f}; neither measured yet). Clocks alone make the shadow "
    f"{100*(s3['clocks only']['b_crit']/gr_b-1):+.0f}%, ruled out by the EHT as well.")
open('checks_output.txt', 'w').write("\n".join(out) + "\n")
json.dump(res, open('results.json', 'w'), indent=1)
