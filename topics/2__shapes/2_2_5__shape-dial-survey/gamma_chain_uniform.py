"""Lee-Yang l^p, chain form with one formula per piece (Dec 10, 2026). Numerical evaluation (mpmath) of an explicit bound.

gamma_chain_closed.py replaced every integral of the chain by finite sums on a grid. Here the grid goes too: each piece
is a single elementary expression in the saddle data (L, Delta, R, T, the curvature Lam and its share c0), so the bound
is one formula in (p, a, s) that can be handed to interval arithmetic over whole ranges of p and s at once.

What replaces the grid (each line is a one-step inequality; lemma_checks() below spot-checks every one):
  * turn of the window, |A(l) - A(1)| for l in [1, lc]:  d/dl A = Im(zs coth(l zs)), and
      (a) zs coth(l zs) = zs + 2 zs/(e^{l u*} - 1), so |dA/dl + Delta/2| <= R/(e^{l L} - 1): the shift of 2A is at most
          xc (S + 2/(e^L - 1));
      (b) zs coth(l zs) = (1/l) v coth v with v = l zs, and |v coth v - 1| <= (|v|^2/3)/(1 - |v|^2/pi^2) from the
          Bernoulli series (|coefficient of v^{2n}| = 2 zeta(2n)/pi^{2n} <= (pi^2/3)/pi^{2n}).
    So cos 2A(l) >= c0 - (the smaller shift), for every l in [1, lc].
  * sinh ratio |sinh zs|^2/|sinh l zs|^2 = (cosh L - cos Delta)/(cosh lL - cos l Delta):
      (a) >= sinh^2(L/2)/cosh^2(lL/2) >= e^{-xc C} ((1 - e^-L)/(1 + e^-L))^2;   (b) >= lc^{-2(1 + eps)}, from
      d/dl log|sinh l zs| = Re(zs coth(l zs)) <= (1 + eps)/l with eps the series bound of (b) above.
    The window curvature on [R, rc] is at least Lam times (cos 2A)(ratio), so one lower bound cRlo covers the window.
  * end of the flat stretch: past the window phi' <= min(0, -D + q/m) with m = |e^{t e^{i theta}} - 1|, and
      m >= e^{tC} - 1,   m >= (2/pi) t S while tS <= pi,   m >= 4y/(4 + y), y = 2 pi C/S, once tS >= pi
    (the last from m^2 = (e^{tC} - 1)^2 + 4 e^{tC} sin^2(tS/2), the two terms crossing on [pi/S, 2 pi/S]). So
    phi' <= -D/2 from the first point tst where these give q/m <= D/2.
  * the bend term of the A tail: s S - s e^{-tC/p} sin(T - tS/p) <= 2 s S t/p for t <= p (sin(T - x) >= sin T - x,
    e^{-y} >= 1 - y), so the A tail falls at rate D/4 up to t = p/8.
  * far out, on [p/8, rh]: log|mu| <= -tC + q e^{-tC} with the bend factor e^{-s p e^{-tC/p} sin(tS/p)} bounded below by
    e^{-C}(2/pi)(S/8) s p on [p/8, p] and by e^{-pi C/(2S)}(2/pi) S s p on [p, rh].
  * polynomial pieces against e^{-hy}: int_0^inf e^{-hy} (y + X)^2 dy = 2/h^3 + 2X/h^2 + X^2/h.
Two ways past the window are both kept and the smaller taken: (A) the second-order majorant out to a switch point past
the flat stretch (Y/D past it, Y up to 3 log p + 16, so that the first-order tails start below 1/p), then the first-order tails; (B) the first-order tails straight from the window's edge (better when s
is a sizeable fraction of p, where the second-order term grows fastest).
What is still numerical: the formula is evaluated in floating point at sampled p and s. It does not yet cover all p
past some P0 and all s; that needs the formula in interval arithmetic over ranges plus a hand bound for p and s past
the last range.
"""
import mpmath as mp, sys
pi = mp.pi

def M2(Lm, b):
    """int over the real line of x^2 exp(-Lm x^2/2 + b x), an upper bound for the half-line integral"""
    return mp.exp(b*b/(2*Lm))*mp.sqrt(2*pi/Lm)*(1/Lm + b*b/Lm**2)

def saddle(p, c, s):
    p = mp.mpf(p); s = mp.mpf(s); a = p - c; q = a - 1; r = mp.sqrt(1 + s*s); az = mp.sqrt(a*a + s*s)
    L = mp.log(az/r); Dl = mp.atan(s) - mp.atan(s/a)               # u* = log z - log(1 + is) = L - i Delta
    T = mp.atan2(Dl, L); S = mp.sin(T); C = mp.cos(T); R = mp.sqrt(L*L + Dl*Dl)
    c0 = mp.sin(mp.acot(s) + 2*T - mp.atan(s/a))                   # = cos 2 delta, exact
    return dict(p=p, s=s, a=a, q=q, r=r, az=az, L=L, Dl=Dl, T=T, S=S, C=C, R=R, Lam=az*r/q, c0=c0)

def uniform(p, c, s, kks=(0.25, 0.5, 1, 1.5, 2, 3, 4, 6, 8, 12, 16, 32, 64, 128, 256), Ys=None):
    """returns (total, x1, K*left, K*right window, K*past the window, K*tails, K*flat leg) for the smallest choice, or None"""
    d = saddle(p, c, s)
    if Ys is None: Ys = (4, 8, 16, 32, 64, 2*mp.log(d['p']) + 8, 3*mp.log(d['p']) + 16)
    p, s, a, q, r, az, L, Dl, T, S, C, R, Lam, c0 = (d[k] for k in 'p s a q r az L Dl T S C R Lam c0'.split())
    x1 = s*R/p*(abs(a + 1 + 2j*s)/(2*az*r) + 1/(12*r) + 1/(12*a*az))                # link 3
    Flo = mp.exp(-1/(6*(r + 1)) - 1/(6*(a + 1)) - 1/(12*a*(a - 1)))                  # link 2
    if x1 >= 1 or c0 <= 0: return None
    K = mp.sqrt(Lam/(2*pi))/(Flo*(1 - x1))
    Lm = Lam*c0; sg = 1/mp.sqrt(Lm); b = s*R/p
    left = (b*b/2 + s/(2*p))*M2(Lm, b)
    D = C + s*S; h = D/2
    cands = [mp.log(1 + 2*q/D)/C]
    y = 2*pi*C/S
    if q <= D and q*(4 + y)/(4*y) <= D/2: cands.append(pi*q/(S*D))
    tst = min(cands)
    phiR = q*mp.log(q/r) - a*L - s*Dl
    us = mp.mpc(L, -Dl); ReZ = -s*mp.im(p*(mp.exp(-us/p) - 1 + us/p))
    rh = (pi*p/2)/S; x0 = rh*C; w0 = s*p*mp.exp(-x0/p)
    if w0 < p/2: fl1 = mp.exp(q*mp.exp(-x0) - ReZ - x0 - w0)*2
    else: fl1 = mp.exp(q*mp.exp(-x0) - ReZ + mp.loggamma(p + 1) - p*mp.log(s*p))
    fl = (fl1 + mp.exp(-x0 + q*mp.exp(-x0) - s*pi*p/2)*(1 + s*(rh + R + 1)*R/p))/mp.exp(phiR)
    ex = -phiR - ReZ + q*mp.exp(-p*C/8)
    far = (mp.exp(ex - p*C/8 - s*p*S*mp.exp(-C)/(4*pi))*(7*p/8)
           + mp.exp(ex - p*C - s*p*S*mp.exp(-pi*C/(2*S))*(2/pi)*S)*min(rh - p, 1/C))
    Bt = lambda t: s*(t*t - R*R)/(2*p)
    wq = lambda t: 0.5*(s*t/p)**2 + s/(2*p)          # W(t) <= wq(t) (t - R)^2 for t >= R
    best = None
    for kk in kks:
        xc = kk*sg; lc = 1 + xc/R
        sh = xc*(S + 2/mp.expm1(L)) if L > 0 else mp.inf          # turn, form (a), as a shift of 2A
        rat = mp.exp(-xc*C)*((1 - mp.exp(-L))/(1 + mp.exp(-L)))**2 if L > 0 else mp.mpf(0)
        if lc*R/2 < 3:                                          # turn and ratio, form (b)
            v2 = (lc*R/2)**2; eps = (v2/3)/(1 - v2/pi**2)
            sh = min(sh, 2*(lc - 1)*eps); rat = max(rat, lc**(-2*(1 + eps)))
        cRlo = (c0 - sh)*rat
        if cRlo <= 0: continue
        rc = R + xc
        r1 = wq(rc)*M2(Lam*cRlo, s*(2*R + xc)/(2*p))
        Ec = -Lam*cRlo*xc**2/2
        t0 = max(rc, tst)
        if t0 > p/8: continue
        opts = []
        # (A) second-order majorant out to tsw = t0 + Y/D, then first-order tails
        O1 = wq(t0)*mp.exp(Bt(t0))*((t0 - R)**3 - xc**3)/3
        for Yk in Ys:
            Y = Yk/D; tsw = t0 + Y; X0 = t0 - R
            if tsw > p/8: continue
            O2 = wq(tsw)*mp.exp(Bt(tsw))*(2/h**3 + 2*X0/h**2 + X0**2/h)
            Esw = Ec - h*Y
            TB = mp.exp(Esw)*((1 + s*R*(tsw - R)/p)/h + s*R/p/h**2)
            tA = mp.exp(Esw + Bt(tsw))*4/D + far
            opts.append((mp.exp(Ec)*(O1 + O2), TB + tA))
        # (B) first-order tails from the window's edge
        TB = mp.exp(Ec)*((t0 - rc)*(1 + s*R*(t0 - R)/p) + (1 + s*R*(t0 - R)/p)/h + s*R/p/h**2)
        g = s*S*t0**2/p
        tA = mp.exp(Ec + Bt(rc) + g)*((t0 - rc) + 4/D) + far
        opts.append((mp.mpf(0), TB + tA))
        for O, tl in opts:
            J = fl + left + r1 + O + tl
            x2 = K*J; tot = x1 + x2 + x1*x2
            if best is None or tot < best[0]: best = (tot, x1, K*left, K*r1, K*O, K*tl, K*fl)
    return best

def lemma_checks():
    """spot checks of the one-step inequalities above: largest (bound side)/(true side) where <= 1 is needed"""
    worst = {}
    def up(k, v): worst[k] = max(worst.get(k, -mp.inf), v)
    for p in [50, 1e3, 1e6]:
        for c in [0, 1]:
            for e in range(-8, 4*int(mp.log10(p)) + 24):
                s = mp.mpf(10)**(e/4.); d = saddle(p, c, s)
                L, R, S, C, T, q = d['L'], d['R'], d['S'], d['C'], d['T'], d['q']
                us = mp.mpc(L, -d['Dl']); zs = us/2; A1 = mp.arg(mp.sinh(zs)/zs)
                for xc in [0.01, 0.1, 0.3, 1.0]:
                    lc = 1 + xc/R
                    if lc*R/2 >= 2: continue
                    A = mp.arg(mp.sinh(lc*zs)/(lc*zs)); v2 = (lc*R/2)**2; eps = (v2/3)/(1 - v2/pi**2)
                    rat = abs(mp.sinh(zs))**2/abs(mp.sinh(lc*zs))**2
                    up('turn, form (b): |A(lc) - A(1)| / bound', abs(A - A1)/((lc - 1)*eps))
                    up('turn, form (a): shift of 2A / bound', 2*abs(A - A1)/(xc*(S + 2/mp.expm1(L))))
                    up('sinh ratio, form (b): bound / true', lc**(-2*(1 + eps))/rat)
                    up('sinh ratio, form (a): bound / true', mp.exp(-xc*C)*((1 - mp.exp(-L))/(1 + mp.exp(-L)))**2/rat)
                y = 2*pi*C/S
                for k in range(1, 60):
                    t = R*mp.mpf(1.15)**k; m = abs(mp.exp(t*(C - 1j*S)) - 1)
                    lo = max(mp.expm1(t*C), 2*t*S/pi if t*S <= pi else 4*y/(4 + y))
                    up('m = |e^(t e^(i theta)) - 1|: bound / true', lo/m)
                    if t <= p:
                        up('bend term / (2 s S t/p)', (s*S - s*mp.exp(-t*C/p)*mp.sin(T - t*S/p))/(2*s*S*t/p))
    return worst

if __name__ == '__main__':
    sys.path.insert(0, '.')
    from gamma_chain_closed import closed
    print('one-step inequalities (largest ratio over 1,500 to 50,000 sampled points each; need <= 1):')
    for k, v in lemma_checks().items(): print('  %-45s %.4f' % (k, v))
    ps = [float(x) for x in sys.argv[1:]] or [300, 500, 1e3, 1e4, 1e6, 1e9, 1e12]
    print('one-formula chain total over s in [0.01, 1e6 p] (8 points per decade), c in {0, 0.5, 1}; need < 1')
    for p in ps:
        w = None
        for c in [0, 0.5, 1]:
            for e in range(-16, 8*int(mp.log10(p) + 6) + 1):
                s = mp.mpf(10)**(e/8.); b = uniform(p, c, s)
                if b is None: w = (mp.inf, c, s) + (0,)*6; break
                if w is None or b[0] > w[0]: w = (b[0], c, s) + b[1:]
        if w[0] == mp.inf: print('p=%g: no bound at c=%g s=%.3g' % (p, w[1], float(w[2]))); continue
        cl = closed(p, w[1], w[2])[0]
        print('p=%g: sup %.3g at c=%g s=%.3g (grid form there %.3g, ratio %.2f) | x1 %.2g, near window %.2g, right window %.2g, '
              'past the window %.2g, tails %.2g, flat leg %.1g | p*sup/log^2 p = %.3f'
              % ((p, float(w[0]), w[1], float(w[2]), float(cl), float(w[0]/cl)) + tuple(float(x) for x in w[3:9])
                 + (float(w[0])*p/float(mp.log(p))**2,)))
        sys.stdout.flush()
