"""Certificate: |Phi(iy) - K(iy)| < |K(iy)| for every real y, 8 <= p <= 50, p - 1 <= a <= p.

Phi(w) = int_0^1 t^(p-1) (1 - t^p)^(a-1) e^(w t) dt is the real transform of the Lee-Yang weight (section N3), and
K(w) = e^w Gamma(a) Gamma(1 + w/p) / (p Gamma(1 + a + w/p)) is the Gamma comparison helix (check B11).
With x = e^-u and s = y/p:  Phi(iy) = e^(iy) Phi_hat(s)/p,  K(iy) = e^(iy) m_hat(s)/p, where
    Phi_hat(s) = int_0^inf mu(u) exp(-i s p (1 - e^(-u/p))) du,   m_hat(s) = int_0^inf mu(u) e^(-i s u) du,
    mu(u) = e^-u (1 - e^-u)^(a-1),   m_hat(s) = Gamma(a) Gamma(1 + is) / Gamma(1 + a + is)   (Euler's Beta integral).
So the claim is |D_hat(s)| < |m_hat(s)| with D_hat = Phi_hat - m_hat, for s >= 0 (s < 0 is the mirror image).

How it is checked (all arithmetic is ball arithmetic, python-flint / Arb, so every number is an enclosure):
  1. Boxes, 0 <= s <= S_far.  Each box in (p, c, s), a = p - c, gets its own contour through the saddle point
     u* = log(1 + (a - 1)/(1 + is)) of the model integrand (0 -> u* -> Re u* + 3 - 5i -> +inf - 5i), on which nothing
     cancels badly.  The centre value of D_hat is a certified integral (acb.integral).  Over the box,
        |D e^(-l.(q - q0))| <= |D(q0)| + sum_i r_i sup|e^(-l.d)| sup|d_i D - l_i D|,
     with l = grad log m_hat at the centre, and the sups bounded by Riemann upper sums of the integrand along the
     contour with every parameter a ball.  On the m side, |M e^(-l.d)| >= |M(q0)| exp(-(second-order term)), from
     |psi'(z)| <= 1/x^2 + 1/x (x = Re z).  Multiplying both sides by the same e^(-l.d) doesn't change the comparison,
     and it takes out the rotation the two share.  Boxes that fail are cut in half along the worst direction.
  2. Far bound, s >= S_far, on the contour 0 -> -5i -> +inf - 5i, by explicit inequalities (see far_cell below).
Run:  python3 gamma_rouche_cert.py            full run, about 40 min on 4 cores; writes gamma_rouche_cert.json
      python3 gamma_rouche_cert.py --quick    a few boxes and far cells, about a minute
"""
import math, sys, os, json, time
from multiprocessing import Pool
from flint import acb, arb, ctx
ctx.prec = 64
DEPTH = 5.0
I = acb(0, 1)

def contour(a0, s0):
    us = complex(math.log(abs(1 + (a0 - 1)/(1 + 1j*s0))), math.atan2(*( (1 + (a0 - 1)/(1 + 1j*s0)).imag, (1 + (a0 - 1)/(1 + 1j*s0)).real )))
    P2 = complex(us.real + 3.0, -DEPTH)
    return [0j, us, P2]

def fvals(u, p, a, s, an):
    """(f_D, f_M) at u; honours the analytic flag at the branch point u = 0."""
    em = (-u).exp(); base = 1 - em
    if not (base.real > 0):
        if an: return None
        R = abs(base).upper()
        bnd = arb(R)**(a.real.lower() - 1) if R <= 1 else arb(R)**(a.real.upper() - 1)
        B = (-I*s*u).exp(); A = (-I*s*p*(1 - (-u/p).exp())).exp()
        tD = abs(em*(A - B)).upper()*bnd; tM = abs(em*B).upper()*bnd
        return acb(arb(0, tD), arb(0, tD)), acb(arb(0, tM), arb(0, tM))
    mu = em*base**(a - 1)
    B = (-I*s*u).exp(); A = (-I*s*p*(1 - (-u/p).exp())).exp()
    return mu*(A - B), mu*B

def center_values(p0, c0, s0, X):
    p, a, s = acb(p0), acb(p0 - c0), acb(s0)
    M = a.gamma()*(1 + I*s).gamma()/(1 + a + I*s).gamma()
    tol = abs(M).lower()*arb(2)**(-34)
    V = contour(p0 - c0, s0) + [None]
    V[3] = complex(V[2].real + X, V[2].imag)
    D = acb(0)
    for z0, z1 in zip(V[:-1], V[1:]):
        z0a, dz = acb(z0.real, z0.imag), acb((z1 - z0).real, (z1 - z0).imag)
        def F(t, an, z0a=z0a, dz=dz):
            r = fvals(z0a + t*dz, p, a, s, an)
            return acb('nan') if r is None else r[0]*dz
        D += acb.integral(F, 0, 1, abs_tol=tol, rel_tol=arb(2)**(-34))
    return D, M, V

def mhat(p0, c0, s0):
    a = acb(p0 - c0); s = acb(s0)
    return a.gamma()*(1 + I*s).gamma()/(1 + a + I*s).gamma()

def tri(x): return 1/x**2 + 1/x            # |psi'(z)| <= tri(Re z), Re z > 0

def sups_shift(u, p, a, s, l):
    """sup over the ball u (and parameter balls) of |d_i f_D - l_i f_D|, i = s, c, p, and of |f_D|."""
    ls, lc, lp = l
    em = (-u).exp(); base = 1 - em
    B = (-I*s*u).exp(); E = (-u/p).exp(); P = p*(1 - E); A = (-I*s*P).exp()
    Q = 1 - E - (u/p)*E
    if not (base.real > 0):
        R = abs(base).upper(); assert R <= 1
        amin = a.real.lower()
        mb = arb(R)**(amin - 1); mbL = arb(R)**(amin - 1.5)*4
        e_ = abs(em).upper()
        fD = e_*mb*abs(A - B).upper()
        dsD = e_*mb*(abs(A*(-I*P - ls)) + abs(B*(-I*u - ls))).upper()
        dcD = e_*(mbL + mb*abs(lc).upper())*abs(A - B).upper()
        dpD = e_*(mbL + mb*abs(lp).upper())*abs(A - B).upper() + e_*mb*abs(A*s*Q).upper()
        return [dsD, dcD, dpD, fD]
    mu = em*base**(a - 1); L = base.log()
    fD = mu*(A - B)
    dsD = mu*(A*(-I*P - ls) - B*(-I*u - ls))
    dcD = (-L - lc)*fD
    dpD = (L - lp)*fD + mu*A*(-I*s)*Q
    return [abs(dsD).upper(), abs(dcD).upper(), abs(dpD).upper(), abs(fD).upper()]

def l1(V, p, a, s, l, tolabs, maxdepth=30, ratio=1.4):
    tot = [arb(0)]*4
    def piece(z0, z1, depth):
        nonlocal tot
        mid = (z0 + z1)/2; rad = abs(z1 - z0)/2
        sup = sups_shift(acb(arb(mid.real, rad), arb(mid.imag, rad)), p, a, s, l)
        if depth < maxdepth:
            pt = sups_shift(acb(mid.real, mid.imag), p, a, s, l)
            if not all(sv <= ratio*pv + tolabs for sv, pv in zip(sup, pt)):
                piece(z0, mid, depth + 1); piece(mid, z1, depth + 1); return
        ln = abs(z1 - z0)
        tot = [t + ln*sv for t, sv in zip(tot, sup)]
    for z0, z1 in zip(V[:-1], V[1:]):
        n = max(4, int(abs(z1 - z0)/0.5))
        for k in range(n):
            piece(z0 + (z1 - z0)*k/n, z0 + (z1 - z0)*(k + 1)/n, 0)
    return tot

def check_cell(p0, rp, c0, rc, s0, rs):
    a0 = p0 - c0
    # constants: grad log m_hat at the centre (floats; any values are valid)
    s0b, a0b = acb(s0), acb(a0)
    lsb = I*((1 + I*s0b).digamma() - (1 + a0b + I*s0b).digamma()); lab_ = a0b.digamma() - (1 + a0b + I*s0b).digamma()
    ls = complex(float(lsb.real.mid()), float(lsb.imag.mid())); la = complex(float(lab_.real.mid()), float(lab_.imag.mid()))
    lc = -la; lp = la
    l = (acb(ls.real, ls.imag), acb(lc.real, lc.imag), acb(lp.real, lp.imag))
    R = [arb(rs), arb(rc), arb(rp)]
    ra = R[1] + R[2]; amin = arb(a0) - ra
    # the constants are midpoints of the true gradient; the leftover first-order term is at most r times the gap
    gap = R[0]*abs(lsb - l[0]).upper() + ra*abs(lab_ - l[2]).upper()
    # M side: log(M e^{-l.d}) - log M0 is second order: |.| <= 1/2 sum r_i r_j H_ij
    Hss = 2*tri(arb(1)) ; Hsa = tri(1 + amin); Haa = tri(amin) + tri(1 + amin)
    q2 = (R[0]**2*Hss + 2*R[0]*ra*Hsa + ra**2*Haa)/2
    q2 = q2 + gap
    M0c = mhat(p0, c0, s0)
    Mlo = abs(M0c).lower()*(-q2).exp()
    X = max(40.0, 12.0 - float(Mlo.mid().log()))
    D0, M0, V = center_values(p0, c0, s0, X)
    p = acb(arb(p0, rp)); c = acb(arb(c0, rc)); s = acb(arb(s0, rs)); a = p - c
    S = l1(V, p, a, s, l, Mlo*arb(2)**(-12)/(X + 10))
    xr = arb(V[3].real); eX = (-xr).exp(); pu = p.real.upper(); su = s.real.upper()
    lab = [abs(x).upper() for x in l]
    tf = 4*eX
    tails = [4*(2*pu + xr + 1 + DEPTH)*eX + lab[0]*tf, 8*eX*eX + lab[1]*tf, 8*eX*eX + 4*su*(2 + (xr + 1 + DEPTH)/arb(p.real.lower()))*eX + lab[2]*tf]
    Lip = [S[i] + tails[i] for i in range(3)]
    grow = (R[0]*abs(ls.real) + R[1]*abs(lc.real) + R[2]*abs(lp.real))
    grow = grow.exp()            # sup |e^{-l.d}| on the cell
    Dup = abs(D0).upper() + tf + grow*(R[0]*Lip[0] + R[1]*Lip[1] + R[2]*Lip[2])
    ratio = Dup/Mlo
    contrib = [float((grow*R[i]*Lip[i]/Mlo).upper()) for i in range(3)] + [float(1 - (-q2).exp().lower())]
    return float(ratio.upper()), float((abs(D0)/abs(M0)).upper()), contrib


# ---------------- far bound ----------------
FAR_DOC = """"""
T = arb(5); ETA0 = arb(1.5)

def dbound(p, a, s):
    k0 = 1 - ETA0**2/(6*p**2); kT = 1 - T**2/(6*p**2)
    V1 = (a + 2).gamma()/(2*p*k0**(a + 2)*s**(a + 1))
    x = kT*ETA0*s; m = a + 2                 # upper incomplete Gamma(m, x) <= x^(m-1) e^-x / (1 - (m-1)/x), x > m-1
    assert (x - (m - 1)).lower() > 0
    V2 = (x**(m - 1)*(-x).exp()/(1 - (m - 1)/x))/(2*p*kT**(a + 2)*s**(a + 1))
    cs = s*p*(T/p).sin()
    assert cs - a + 1 > 0
    HA = p*p.gamma()/(cs - a + 1)**p
    HB = (-T*s).exp()*(2**a - 1)/a
    return V1 + V2 + HA + HB

def mhat_abs_lo(amax, s):
    """|m_hat| decreases in a (d/da log|m| = psi(a) - Re psi(1+a+is) < 0) and in s; amax, s are points."""
    a = acb(amax); s = acb(s)
    return abs(a.gamma()*(1 + I*s).gamma()/(1 + a + I*s).gamma()).lower()

def _far_cell(plo, phi, S, S2fac=30.0, steps_per_a=4):
    """True if ratio < 1 for all s >= S, all p in [plo, phi], a in [p-1, p]; checked on a-subcells."""
    worst = 0.0
    na = 20
    for i in range(na):                       # sub-cells in (p, a): p ball and c ball
        cl, ch = i/na, (i + 1)/na
        p = arb((plo + phi)/2, (phi - plo)/2); c = arb((cl + ch)/2, (ch - cl)/2); a = p - c
        amax = a.upper()
        S2 = S2fac*float(amax)
        s = arb(S); kT = 1 - T**2/(6*p**2)
        
        while float(s.lower()) < S2:
            s1 = arb((s*(1 + 1/(steps_per_a*amax))).upper())
            # need lower bound of |m_hat(s1)| over the a-ball: use a-ball directly
            r = (dbound(p, a, s)/mhat_abs_lo(amax, s1)).upper()
            worst = max(worst, float(r))
            if not r < 1: return False, worst, float(s.mid())
            s = s1
        # beyond S2: crude lower bound, product is decreasing, so check at S2 only
        r = (dbound(p, a, s)*(a**2 + s**2)**(a/2)*arb(0.5).exp()/a.gamma()).upper()
        worst = max(worst, float(r))
        if not r < 1: return False, worst, float(s.mid())
    return True, worst, None


def far_cell(plo, phi, S):
    """the far bound runs at 80 bits"""
    old = ctx.prec; ctx.prec = 80
    try: return _far_cell(plo, phi, S)
    finally: ctx.prec = old

# ---------------- driver ----------------
def cover(p0, rp, c0, rc, s0, rs, log, maxn=200000):
    stack = [(p0, rp, c0, rc, s0, rs)]; n = 0; worst = 0.0; minr = [9, 9, 9]
    while stack:
        q = stack.pop(); n += 1
        if n > maxn: return False, n, worst, minr
        r, rc0, con = check_cell(*q)
        if r < 1:
            worst = max(worst, r); minr = [min(minr[0], q[5]), min(minr[1], q[3]), min(minr[2], q[1])]; continue
        pp, rpp, cc, rcc, ss, rss = q
        k = max(range(3), key=lambda i: con[i])
        if k == 0: stack += [(pp, rpp, cc, rcc, ss - rss/2, rss/2), (pp, rpp, cc, rcc, ss + rss/2, rss/2)]
        elif k == 1: stack += [(pp, rpp, cc - rcc/2, rcc/2, ss, rss), (pp, rpp, cc + rcc/2, rcc/2, ss, rss)]
        else: stack += [(pp - rpp/2, rpp/2, cc, rcc, ss, rss), (pp + rpp/2, rpp/2, cc, rcc, ss, rss)]
    return True, n, worst, minr
def s_far(plo, phi):
    best = None
    for k in range(4, 40):            # S = k*phi/4, smallest that passes on every 0.1-cell
        S = k*phi/4
        if all(far_cell(plo + 0.1*j, plo + 0.1*(j + 1), S)[0] for j in range(int(round((phi - plo)/0.1)))):
            return S
    raise RuntimeError("no far threshold")

def slab(plo):
    phi = plo + 0.5; t = time.time()
    S = s_far(plo, phi)
    n = 0; worst = 0.0; minr = [9, 9, 9]; s = 0.0; ok = True
    while s < S - 1e-12:
        ds = 1.0 if s < 2*phi else 2.0
        ds = min(ds, S - s)
        res = cover(plo + 0.25, 0.25, 0.5, 0.5, s + ds/2, ds/2, None)
        ok = ok and res[0]; n += res[1]; worst = max(worst, res[2]); minr = [min(x, y) for x, y in zip(minr, res[3])]
        if not res[0]: break
        s += ds
    out = dict(p=[plo, phi], S_far=S, boxes_ok=ok, cells=n, worst_box_ratio=worst, min_radii_s_c_p=minr, seconds=round(time.time() - t, 1))
    with open(f"gamma_rouche_slabs/slab_{plo:05.2f}.json", "w") as f: json.dump(out, f)
    return out


def quick():
    t = time.time()
    for args in [(8.25, 0.25, 0.5, 0.5, 2.5, 0.5), (29.75, 0.25, 0.5, 0.5, 30.5, 0.5), (49.75, 0.25, 0.5, 0.5, 100.5, 0.5)]:
        res = cover(*args, None)
        print("boxes", args, "ok" if res[0] else "FAIL", "cells", res[1], "worst", round(res[2], 4))
    for (plo, phi, S) in [(8, 8.1, 17.0), (29.9, 30.0, 105.0), (49.9, 50, 162.5)]:
        ok, worst, _ = far_cell(plo, phi, S)
        print("far", (plo, phi, S), "ok" if ok else "FAIL", "worst", round(worst, 4))
    print(f"{time.time() - t:.0f} s")

if __name__ == "__main__":
    if "--quick" in sys.argv:
        quick(); sys.exit(0)
    if "--far" in sys.argv:            # recompute every slab's far threshold and compare with the saved one
        bad = 0
        for k in range(84):
            plo = 8 + 0.5*k; row = json.load(open(f"gamma_rouche_slabs/slab_{plo:05.2f}.json"))
            S = s_far(plo, plo + 0.5); bad += (S != row["S_far"])
        print("far thresholds recomputed:", 84 - bad, "of 84 match"); sys.exit(0)
    os.makedirs("gamma_rouche_slabs", exist_ok=True)
    todo = [8 + 0.5*k for k in range(84)]
    todo = [p for p in todo if not os.path.exists(f"gamma_rouche_slabs/slab_{p:05.2f}.json")]
    todo.sort(key=lambda p: -p)
    with Pool(4) as pool:
        for o in pool.imap_unordered(slab, todo):
            print(json.dumps(o), flush=True)
    rows = [json.load(open(f"gamma_rouche_slabs/slab_{8 + 0.5*k:05.2f}.json")) for k in range(84)]
    summary = dict(range_p=[8, 50], range_a="p - 1 <= a <= p", slabs=len(rows), all_boxes_ok=all(x["boxes_ok"] for x in rows),
                   cells=sum(x["cells"] for x in rows), worst_box_ratio=max(x["worst_box_ratio"] for x in rows),
                   S_far_min=min(x["S_far"] for x in rows), S_far_max=max(x["S_far"] for x in rows),
                   cpu_seconds=round(sum(x["seconds"] for x in rows)), slab_rows=rows)
    json.dump(summary, open("gamma_rouche_cert.json", "w"), indent=1)
    print("ALL CERTIFIED" if summary["all_boxes_ok"] else "NOT ALL CERTIFIED", summary["cells"], "boxes")
