"""A closed-form floor under the corner lift (Dec 18, 2026): one expression, every wave k, every p from 1 to 2.5.

F(s) = p int_0^1 (1-x^p)^(p-1) x^(p-1) e^{isp(x-1)} dx (a = p, as corner_zeros.py). Its zeros near the real line sit at
height Im S = c * h(p), with h(p) = (p - 1) ln p / p the balance height (corner_zeros.py, CZ4).
Where the floor comes from (paper, Watson's lemma at each end, cited): with u = x^p the two end waves are
  near end (x = 1):  Gamma(p) (is)^(-p) [1 + O(1/s)],  the O(1/s) term i(p^2 - 1)/(2s) is purely imaginary to first order;
  far end (x = 0):   p Gamma(p) e^{-isp} (-isp)^(-p) [1 + beta + ...],  beta = -(p - 1) Gamma(2p)/Gamma(p) (-isp)^(-p),
from expanding (1 - x^p)^(p-1) = 1 - (p - 1) x^p + ... . Setting near + far = 0 and taking the real part of the log:
  p Im S = (p - 1) ln p - Re beta + (smaller terms),  Re beta = -(p - 1) Gamma(2p) cos(pi p/2) / (Gamma(p) (p Re s)^p),
and the leading zero has p Re s = pi (2k + p - 1). So the lift is at least, in closed form,
  c(k, p) = 1 + Gamma(2p) cos(pi p/2) / (Gamma(p) ln p (pi (2k + p - 1))^p),    c(k, 1) = 1 - 1/(4k).
CF1  the floor against the zeros, numerical: for k = 1, 2, 3, 5, 10, 20, 40 and p from 1.0001 to 2.5 the zero's
     Im S / h(p) sits above c(k, p) every time; the gap at p = 1 shrinks a little slower than 1/k^2 (a log k factor) and stays positive.
CF2  the gap times k^2 at p = 1.0001, to show the next term's sign and size.
CF3  exact identity (Dec 22, paper): rotating each end's path onto a ray, F = near + far with
       near = N0(s) * n(s),  far = e^{-isp} Phi0(s) * phi(s),  |N0/Phi0| = p^(p-1),
     where n = E[w_N(Y)^(p-1)] and phi = E[w_F(Y)^(p-1)] are averages over Y ~ Gamma(p, rate ps) of
       w_N(y) = (1 + iy) ((1 + iy)^p - 1)/(i p y)   (the near end: p bent steps of iy, over their straight length),
       w_F(y) = 1 - (iy)^p                          (the far end).
     So at every zero, exactly,  Im S = h(p) + (ln|n(S)| - ln|phi(S)|)/p.  Checked at the computed zeros to 12 digits.
CF4  the lift at p = 1 in closed form (paper): expanding CF3 to second order in delta = p - 1, the first-order parts of
     the two ends are mirror images (w_N and w_F are conjugate at p = 1) and cancel, and
       c_k = 1 + sigma int_0^inf G0(y) e^{-sigma y} dy,  sigma = 2 pi k,
       G0(y) = atan(y)/y + ln(1 + y^2)/2 - 1 - (pi y/2 + y^2 ln y)/(1 + y^2).
     Printed against CZ2's numerical-derivative values (they agree to every digit CZ2 gives).
CF5  the floor at p = 1 for every k (paper proof): G0(y) + pi y/2 = A(y) + B(y) with
       y A(y) = int_0^y ln|1 + it| dt >= 0   (the derivative of y A is ln|1 + iy|: an area under a positive curve),
       B(y) = y^2 (pi y/2 - ln y)/(1 + y^2) > 0   (pi y/2 - ln y is smallest at y = 2/pi, where it is 1 + ln(pi/2)).
     Since sigma int (pi y/2) e^{-sigma y} dy = pi/(2 sigma) = 1/(4k), c_k >= 1 - 1/(4k) > 0 for EVERY k, with the gap
     sigma int (A + B) e^{-sigma y} dy. Printed: A + B on a log grid (a spot check of the proof, not part of it).
CF6  toward every p (numerical): two one-line inequalities, |phi| <= E|w_F|^delta (the triangle inequality) and
     |n| >= Re n, turn CF3 into Q = ln Re n - ln E|w_F|^delta + delta |cos(pi p/2)| E[Y^p] >= 0, which implies the
     floor. Printed: Q / (delta^2/sigma^2) at real sigma = pi (2k + p - 1): positive from p = 1.01 to 1.6 for every k
     tried and growing with k; it fails at p = 2, where the triangle inequality throws away too much (kept miss). The
     corner only needs p up to 1.08, where the two circles take over.
CF7  no zero ON the real line for 1 < p <= p(p - 1) = 1 (the golden ratio, 1.618), one argument for every s: at a real
     zero CF3 forces ln|n| - ln|phi| = -(p - 1) ln p. Two pointwise facts, for every t > 0,
       (i)  Re w_N(t)^delta >= 1,
       (ii) H(t) = Re w_N(t)^delta - (1 + 2 c t^p + t^(2p))^(delta/2) + delta c t^p >= 0,  c = sin(pi delta/2),
     averaged under the Gamma weight, give Re n >= 1 and Re n >= E|w_F|^delta - delta c E[Y^p], so
       ln|n| - ln|phi| >= ln Re n - ln E|w_F|^delta >= -delta c E[Y^p] = -delta c Gamma(2p)/(Gamma(p) sigma^p),
     which is above -(p - 1) ln p once sigma = ps exceeds sigma*(p) (about pi/2). Below that, s <= pi/p, the first
     half-turn fact (proved by hand, Im F_g > 0 for ps <= pi) leaves no zero. (i) and (ii) are checked here on a grid
     (t from 1e-6 to 1e8, 67 values of p), not yet proved by hand. Each has a named edge (kept misses): (i) fails past
     the golden ratio, where delta * p > 1 lets w_N^delta turn past a right angle far out; (ii) fails past p = 5/3,
     near t = 0, where its t^2 coefficient (2 - 3 delta)(delta + 2)(delta + 3)/(24 delta) (worked out by hand from the
     small-t expansions) turns negative. With c_k > 0 (CF5) the
     zeros leave the line upward at p = 1 and can never come back to it while p <= 1.618.
CF8  the two pointwise facts by hand (Dec 22, paper), in the angle beta = arctan t of the near end's first step:
     (i) PROVED for 1 < p <= 1.3618. Two facts about the factor's turn and stretch: 0 <= arg w_N <= p beta (q averages
       vectors whose turns lie in [0, delta beta]), and ln|w_N| >= ln(cos(delta beta/2)/cos beta) >= 0 (each such vector
       is at least 1 long, so q is at least cos(delta beta/2) long along their bisector; and 1 + t^2 = sec^2 beta). With
       e^x >= 1 + x, cos x >= 1 - x^2/2 and -ln cos y <= (2/pi) y^2 for y <= pi/4 (tan below its chord), (i) follows
       when (1 - delta^2/pi)(1 - delta^2 p^2 pi^2/8) >= delta p^2, true up to p = 1.3618 (worst at beta = pi/2).
     (ii) its leading part PROVED for every t: H / delta^2 -> H2(t) = A(t) + B(t) - arctan(t)^2/2 as p -> 1, and
       B - beta^2/2 >= (1 + ln(pi/2) - pi^2/8) sin^2 beta = 0.218 sin^2 beta > 0, by Jordan's inequality
       beta <= (pi/2) sin beta (the sine arc above its chord) and pi t/2 - ln t >= 1 + ln(pi/2). Its remainder: five
       textbook inequalities (e^x >= 1 + x + x^2/2, cos x >= 1 - x^2/2, the Taylor bound e^x <= 1 + x + x^2/2 + x^3 e^x/6
       for x >= 0, ln(A/B) >= 1 - B/A, and the two turn/stretch facts above) turn (ii) into one elementary inequality
       G(t, p) >= 0 whose p -> 1 limit is H2; G holds on the grid up to p = 1.39 (printed), not yet proved by hand.
CF9  (ii) PROVED for 1 < p <= 1.2 (Dec 22, paper). Writing |w_F|^2 = sec^2 beta (1 + X) with
       X = 2c t^p cos^2 beta + sin^2 beta (t^(2 delta) - 1), and using CF8's turn and stretch facts, ln cos y >= -(2/pi) y^2,
       Bernoulli (1 + X)^(delta/2) <= 1 + delta X/2 and 1 - cos^(2 - delta) beta >= (1 - delta/2) sin^2 beta, gives
       H >= delta^2 K with K = a t^p sin^2 beta - sec^delta beta [sin^2 beta (t^(2 delta) - 1)/(2 delta) + beta^2 kappa],
       a = (sin(pi delta/2)/delta)(1 - delta/2), kappa = p^2/2 + delta/(2 pi). Every piece moves the wrong way as delta
       grows (a falls, kappa and the powers rise; for t >= 1 this is after dividing by t^delta, since t^p itself rises there),
       so K >= 0 for all delta <= 0.2 follows from delta = 0.2 alone, in two
       named stretches of the first step's turn beta:
       beta <= pi/4 (t <= 1): beta/sin beta <= pi/(2 sqrt 2), and a t^(1+delta) + (1 - t^(2 delta))/(2 delta) has one
         minimum, at t* = (a(1 + delta))^(-1/(1 - delta)); there it is 1.2098 against 2^(delta/2)(pi^2/8) kappa = 0.9941.
       beta >= pi/4 (t >= 1): beta^2 <= (pi/2 - pi/(4t))^2 (arctan below its chord on [0, 1]), t^(2 delta) - 1 <= 2 delta (t - 1)
         (concave), and (2 - s)^2 (1 + s^2) <= 4 - 2s on [0, 1] (the difference is s(1 - s)^2 (2 - s)), with s = 1/t,
         leave a quadratic in s whose top, times 2^(delta/2), is 1.2830 against a = 1.3906.
     Printed: H - delta^2 K >= 0 and K >= 0 on the grid (spot checks), and the two numbers above.
CF10 no zero anywhere in the closed lower half-plane for 1 < p <= 1.2 (Dec 22): zeros from far out ruled out.
     The zero set is symmetric under s -> -conj(s), so take Re s >= 0 and write sigma = ps = |sigma| e^{-i eta}.
     0 <= Re sigma <= pi: no zero, for every Im sigma (the half-turn fact: Im E[e^{i sigma X}] = E[e^{-(Im sigma) X} sin(X Re sigma)] > 0).
     Re sigma >= pi: rotate each end's ray by eta, so n and phi are true Gamma(p, |sigma|) averages of the two factors
       along the ray at angle eta; a zero then needs  M = (p - 1) ln p + ln|n| - ln|phi| + |sigma| sin eta = 0.
       eta <= pi/4: M is the real-line quantity (positive, CF7-CF9) plus |sigma| sin eta >= (2 sqrt 2/pi)|sigma| eta,
         minus the change of ln|n/phi| along the arc, at most |sigma| eta sup|Lambda'|; and |Lambda'| <= (sqrt p/|sigma|)
         (||W_N - 1||/|n| + ||W_F - 1||/|phi|) by writing n' = E[(p - |sigma|T)(W - 1)]/sigma and Cauchy-Schwarz, with
         |n| >= 0.72 and |phi| >= 0.80 from the turn of each factor. Printed: sup of that bound, about 0.09 against
         2 sqrt 2/pi = 0.90 (the two norms evaluated by quadrature). By hand (paper): |e^z - 1| <= |z| e^|z|,
         |ln W_N|/delta <= (1 + sqrt 2) p t + 0.444 (stretch between (cos eta)^p cos(3 pi delta/8) and (1 + t)^p, turn at
         most p sqrt 2 t); at the far end the exponential's size is the stretch itself, e^(2 delta |ln w_F|) <=
         (1 + t^p)^(2 delta) e^(delta pi) <= (1 + 2 delta t^p) e^(delta pi) (|ln w_F| <= 2 t^p alone inside the exponential would
         have an infinite average); Bernoulli and the Gamma moments E[T^k e^{cT}] then give the norms 0.783
         and 0.340 at the worst corner (p = 1.2, |sigma| = pi), with |n| >= 0.7726 and |phi| >= 0.9511 (the far factor's
         real part is at least 1), so |Lambda'| <= 0.478 < 0.900. Every piece grows with p and shrinks with |sigma|.
       eta >= pi/4: |n| >= 0.72 (pi/|sigma|)^(2 delta) (|1 + ua| >= cos eta >= pi/|sigma| on the ray) and
         |phi| <= 1 + delta Gamma(2p)/(Gamma(p)|sigma|^p) (Bernoulli), against e^{-|sigma|/sqrt 2}: the log of the
         ratio rises in |sigma| past 0.57 and is positive at pi sqrt 2 (paper; printed: the smallest margin).
     With CF7-CF9 this closes the corner for 1 < p <= 1.2: F has no zero with Im s <= 0, so G has only real zeros there,
     on paper (the constant now by hand too). Not yet: p from 1.2 to 1.33.
The floor is derived on paper to first order and checked numerically; it is PROVED (on paper) in the limit p -> 1 for
every k (CF5); for p > 1 it rests on CF6's Q >= 0, which is checked, not proved, and on S's tiny tilt off the real
axis, which CF6 ignores. Past p = 3, cos(pi p/2) turns positive and the correction lifts instead of lowering:
a named change of shape, outside the corner. mpmath (20 digits); a few minutes; run by hand.
"""
import mpmath as mp

from corner_zeros import F

mp.mp.dps = 20
K = (1, 2, 3, 5, 10, 20, 40)
P = (1.0001, 1.02, 1.05, 1.08, 1.1, 1.2, 1.5, 2, 2.5)


def h(p): P_ = mp.mpf(p); return (P_ - 1)*mp.log(P_)/P_


def floor(k, p):
    """The closed-form floor c(k, p) under Im S / h(p) (its p = 1 limit is 1 - 1/(4k))."""
    P_ = mp.mpf(p)
    if P_ == 1: return 1 - mp.mpf(1)/(4*k)
    return 1 + mp.gamma(2*P_)*mp.cos(mp.pi*P_/2)/(mp.gamma(P_)*mp.log(P_)*(mp.pi*(2*k + P_ - 1))**P_)


def zero(k, p):
    """The k-th zero of F near the real line, started from the leading-order guess at the floor height."""
    P_ = mp.mpf(p)
    return mp.findroot(lambda s: F(P_, s), mp.mpc(mp.pi*(P_ + 2*k - 1)/P_, h(P_)*floor(k, P_)), tol=1e-18, verify=False)


def lift(k, p): return mp.im(zero(k, p))/h(p)


def w_near(y, p):
    """The near end's factor: p bent steps of iy (the aggregate ((1 + iy)^p - 1)) over their straight length p*iy, times 1 + iy."""
    a = 1j*y; return (1 + a)*((1 + a)**p - 1)/(p*a)


def w_far(y, p): return 1 - (1j*y)**p


def gamma_average(g, p, sig):
    """E[g(Y)] for Y ~ Gamma(p, rate sig) (sig may be complex: then it is the same integral, no longer an average)."""
    r = 1/abs(sig)
    return sig**p/mp.gamma(p)*mp.quad(lambda y: y**(p - 1)*g(y)*mp.exp(-sig*y), [0, r, 5*r, 1, 10, mp.inf])


def G0(y): return mp.atan(y)/y + mp.log1p(y*y)/2 - 1 - (mp.pi*y/2 + y*y*mp.log(y))/(1 + y*y)


def c_exact(k):
    """The second-order lift c_k at p = 1, from CF4's closed form."""
    sig = 2*mp.pi*k; return 1 + sig*mp.quad(lambda y: G0(y)*mp.exp(-sig*y), [0, 1/sig, 1, 10, mp.inf])


def pointwise_facts(p):
    """CF7: the smallest (Re w_N^delta - 1)/(delta min(t^2, 1)) and H/(delta^2 t^2/(1 + t)) over a log grid of t, and sigma*(p)."""
    P = mp.mpf(p); d = P - 1; c = mp.sin(mp.pi*d/2); lo1 = lo2 = mp.inf
    for e in range(-180, 241):
        t_ = mp.mpf(10)**(mp.mpf(e)/30); r = mp.re(w_near(t_, P)**d)
        lo1 = min(lo1, (r - 1)/(d*min(t_*t_, 1)))
        lo2 = min(lo2, (r - (1 + 2*c*t_**P + t_**(2*P))**(d/2) + d*c*t_**P)/(d**2*t_**2/(1 + t_)))
    return lo1, lo2, (c*mp.gamma(2*P)/(mp.gamma(P)*mp.log(P)))**(1/P)


def turn_stretch_ok(p):
    """CF8: check 0 <= arg w_N <= p beta and ln|w_N| >= ln(cos(delta beta/2)/cos beta) on the log grid of t."""
    P = mp.mpf(p); d = P - 1; ok = True
    for e in range(-180, 241):
        t_ = mp.mpf(10)**(mp.mpf(e)/30); w = w_near(t_, P); b = mp.atan(t_)
        ok = ok and 0 <= mp.arg(w) <= P*b + 1e-20 and mp.log(abs(w)) >= mp.log(mp.cos(d*b/2)/mp.cos(b)) - 1e-20
    return ok


def H2(t_):
    """The p -> 1 limit of H / delta^2 (CF8)."""
    b = mp.atan(t_)
    return b/t_ + mp.log1p(t_*t_)/2 - 1 + t_*t_*(mp.pi*t_/2 - mp.log(t_))/(1 + t_*t_) - b*b/2


def G_elem(t_, p):
    """CF8: the elementary lower bound for H after the five textbook inequalities."""
    P = mp.mpf(p); d = P - 1; c = mp.sin(mp.pi*d/2); b = mp.atan(t_)
    A = b/t_ + mp.log1p(t_*t_)/2 - 1; lnq = d*A - (d*b/2)*mp.tan(d*b/2)/2
    g = lnq + c*t_**(P + 2)/(1 + t_*t_) - t_*t_*(t_**(2*d) - 1)/(2*(1 + t_*t_))
    lam = (P/2)*mp.log1p(t_*t_); lN = max(0, mp.log1p(t_*t_)/2 + lnq); lF = mp.log1p(2*c*t_**P + t_**(2*P))/2
    return d*g - (d*d/2)*((P*b)**2*(1 + d*lam + d*d*lam*lam/2) - lN**2 + lF**2 + (d/3)*lF**3*mp.exp(d*lF))


def K_elem(t_, p):
    """CF9: the elementary function with H >= delta^2 K."""
    P = mp.mpf(p); d = P - 1; c = mp.sin(mp.pi*d/2); b = mp.atan(t_); s2 = t_*t_/(1 + t_*t_)
    return (c/d)*(1 - d/2)*t_**P*s2 - mp.sqrt(1 + t_*t_)**d*(s2*(t_**(2*d) - 1)/(2*d) + b*b*(P*P/2 + d/(2*mp.pi)))


def H_exact(t_, p):
    P = mp.mpf(p); d = P - 1; c = mp.sin(mp.pi*d/2)
    return mp.re(w_near(t_, P)**d) - (1 + 2*c*t_**P + t_**(2*P))**(d/2) + d*c*t_**P


def W_ray(which, y, p):
    """The factor^delta continued along a ray (turns add, no wrap): which = 'N' near, 'F' far."""
    d = p - 1; a = 1j*y
    if which == 'N':
        return mp.exp(d*(mp.log(1 + a) + mp.log(((1 + a)**p - 1)/(p*a))))
    return mp.exp(d*mp.log(1 - a**p))


def ray_norm(which, p, r, eta):
    """sqrt E|W(T e^{i eta}) - 1|^2 for T ~ Gamma(p, rate r) (CF10)."""
    P = mp.mpf(p); e = mp.exp(1j*eta)
    g = lambda x: x**(P - 1)*abs(W_ray(which, x*e, P) - 1)**2*mp.exp(-r*x)
    return mp.sqrt(r**P/mp.gamma(P)*mp.quad(g, [0, 1/r, 5/r, 2, 10, mp.inf]))


def q_margin(k, p):
    """CF6's Q at real sigma = pi(2k + p - 1), divided by delta^2/sigma^2."""
    P = mp.mpf(p); d = P - 1; sig = mp.pi*(2*k + P - 1)
    re_n = mp.re(gamma_average(lambda y: w_near(y, P)**d, P, sig)); far = gamma_average(lambda y: abs(w_far(y, P))**d, P, sig)
    Q = mp.log(re_n) - mp.log(far) - d*mp.cos(mp.pi*P/2)*mp.gamma(2*P)/(mp.gamma(P)*sig**P)
    return Q/(d**2/sig**2)


if __name__ == "__main__":
    print("CF1  Im S / h(p) for the k-th zero, and the floor c(k, p) (zero / floor)")
    worst = mp.inf
    for k in K:
        row = []
        for p in P:
            r, f = lift(k, p), floor(k, p); worst = min(worst, r - f); row.append("%.4g: %.4f/%.4f" % (p, r, f))
        print("  k %2d  " % k + "  ".join(row))
    print("  smallest gap zero - floor: %.2e (positive: the floor holds at every point tried)" % worst)
    print("CF2  gap times k^2 at p = 1.0001: " + "  ".join("k=%d %.3f" % (k, (lift(k, 1.0001) - floor(k, 1.0001))*k**2) for k in K))
    print("CF3  Im S against h(p) + (ln|n| - ln|phi|)/p at the computed zero")
    for k, p in ((1, 1.05), (1, 1.5), (3, 1.2), (10, 1.1), (1, 2.0)):
        P = mp.mpf(p); d = P - 1; S = zero(k, P); sig = P*S
        n = gamma_average(lambda y: w_near(y, P)**d, P, sig); ph = gamma_average(lambda y: w_far(y, P)**d, P, sig)
        print("  k %2d p %.4g  Im S %s  identity %s" % (k, p, mp.nstr(mp.im(S), 12), mp.nstr(h(P) + (mp.log(abs(n)) - mp.log(abs(ph)))/P, 12)))
    print("CF4  c_k at p = 1 from the closed form (CZ2 gave 0.8270 0.9008 0.9300 0.9557 0.9767 0.9969)")
    print("  " + "  ".join("k=%d %.6f" % (k, c_exact(k)) for k in (1, 2, 3, 5, 10, 80)))
    print("CF5  A + B on a log grid of y from 1e-8 to 1e8 (must be >= 0): smallest %.3e" % min(G0(mp.mpf(10)**(e/50)) + mp.pi*mp.mpf(10)**(e/50)/2 for e in range(-400, 401)))
    print("CF6  Q / (delta^2/sigma^2) (positive means the floor follows)")
    for k in (1, 2, 5, 10, 40):
        print("  k %2d  " % k + "  ".join("p %.3g: %.2f" % (p, q_margin(k, p)) for p in (1.01, 1.05, 1.1, 1.3, 1.6, 2.0)))
    print("CF7  pointwise facts (i) and (ii), scaled (both must stay >= 0), and sigma*(p) (must stay below pi)")
    rows = [(p,) + pointwise_facts(p) for p in [1.0001, 1.001, 1.005] + [1 + 0.01*i for i in range(1, 62)] + [1.615, 1.618]]
    print("  smallest (i): %.4f   smallest (ii): %.4f   largest sigma*: %.3f" % (min(r[1] for r in rows), min(r[2] for r in rows), max(r[3] for r in rows)))
    print("  past the golden ratio: " + "  ".join("p %.2f: (i) %.3g (ii) %.3g" % ((p,) + pointwise_facts(p)[:2]) for p in (1.7, 1.8, 2.0)))
    print("CF8  (i): the turn and stretch facts hold on the grid: " + "  ".join("p %.2f %s" % (p, turn_stretch_ok(p)) for p in (1.01, 1.1, 1.3, 1.6)))
    print("     (i) by hand up to p = %.5f" % (1 + mp.findroot(lambda d: (1 - d*d/mp.pi)*(1 - d*d*(1 + d)**2*mp.pi**2/8) - d*(1 + d)**2, 0.3)))
    T = [mp.mpf(10)**(mp.mpf(e)/40) for e in range(-320, 321)]
    print("     (ii) leading part: smallest (H2 - 0.218 sin^2 beta)/sin^2 beta on the grid %.4f" % min((H2(x) - (1 + mp.log(mp.pi/2) - mp.pi**2/8)*x*x/(1 + x*x))/(x*x/(1 + x*x)) for x in T))
    print("     (ii) elementary bound G / (delta^2 t^2/(1 + t)), smallest over t: " + "  ".join("p %.4g: %.3f" % (p, min(G_elem(x, p)/((p - 1)**2*x*x/(1 + x)) for x in T)) for p in (1.001, 1.01, 1.05, 1.08, 1.2, 1.3, 1.4)))
    d0 = mp.mpf('0.2'); a0 = (mp.sin(mp.pi*d0/2)/d0)*(1 - d0/2); k0 = (1 + d0)**2/2 + d0/(2*mp.pi); ts_ = (a0*(1 + d0))**(-1/(1 - d0)); m0 = mp.pi**2/16*k0
    print("CF9  at delta = 0.2: t <= 1 minimum %.4f vs %.4f;  t >= 1 top %.4f vs a = %.4f" % (a0*ts_**(1 + d0) + (1 - ts_**(2*d0))/(2*d0), 2**(d0/2)*mp.pi**2/8*k0, 2**(d0/2)*(1 + (4*m0 - 1)**2/(8*m0)), a0))
    for p in (1.01, 1.1, 1.2):
        print("     p %.2f: smallest (H - delta^2 K) and K, each over delta^2 t^2/(1 + t) or t^2/(1 + t): %.4f  %.4f" % (p, min((H_exact(x, p) - (p - 1)**2*K_elem(x, p))/((p - 1)**2*x*x/(1 + x)) for x in T), min(K_elem(x, p)/(x*x/(1 + x)) for x in T)))
    sup = max(mp.sqrt(p)/r*(ray_norm('N', p, r, e)/mp.mpf('0.72') + ray_norm('F', p, r, e)/mp.mpf('0.80')) for p in (1.01, 1.1, 1.2) for r in (mp.pi, 5, 10, 50) for e in (0, mp.pi/8, mp.pi/4))
    print("CF10 sup |Lambda'| bound over p <= 1.2, |sigma| >= pi, eta <= pi/4: %.4f (needs < %.4f)" % (sup, 2*mp.sqrt(2)/mp.pi))
    P = mp.mpf('1.2'); d = P - 1
    print("     eta >= pi/4 at p = 1.2: smallest margin over |sigma| >= pi sqrt 2: %.4f" % min(mp.mpf('0.72')*(mp.pi/s)**(2*d) - P**(-d)*mp.exp(-s/mp.sqrt(2))*(1 + d*mp.gamma(2*P)/(mp.gamma(P)*s**P)) for s in [mp.pi*mp.sqrt(2)*mp.mpf('1.05')**i for i in range(120)]))
    lo = -(P*mp.log(mp.cos(mp.pi/4)) + mp.log(mp.cos(d*3*mp.pi/8))); Ac = (1 + mp.sqrt(2))*P; cc = 2*d*Ac; r = mp.pi
    Mo = lambda k: (r/(r - cc))**P*mp.gamma(P + k)/(mp.gamma(P)*(r - cc)**k); Et = lambda q: mp.gamma(P + q)/(mp.gamma(P)*r**q)
    nN = mp.sqrt(d**2*mp.exp(2*d*lo)*(Ac*Ac*Mo(2) + 2*Ac*lo*Mo(1) + lo*lo*Mo(0))); nF = mp.sqrt(d**2*4*(Et(2*P) + 2*d*Et(3*P))*mp.exp(d*mp.pi))
    print("     by hand at p = 1.2, |sigma| = pi: norms %.3f and %.3f, |n| >= %.4f, |phi| >= %.4f, so |Lambda'| <= %.3f" % (nN, nF, mp.exp(-d*lo)*mp.cos(d*P*3*mp.pi/4), mp.cos(d*mp.pi/2), mp.sqrt(P)/r*(nN/(mp.exp(-d*lo)*mp.cos(d*P*3*mp.pi/4)) + nF/mp.cos(d*mp.pi/2))))
