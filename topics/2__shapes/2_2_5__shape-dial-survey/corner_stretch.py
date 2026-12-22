"""Stretching the corner's inequality (ii) from p = 6/5 toward p = 4/3 (Dec 22, 2026; branch work).

Same notation as corner_floor.py (CF7 to CF10): delta = p - 1, c = sin(pi delta/2), a = (c/delta)(1 - delta/2),
kappa = p^2/2 + delta/(2 pi), beta = arctan t, A(t) = arctan(t)/t + ln(1 + t^2)/2 - 1.
ST1  keeping the near end's stretch term: ln|q| >= delta A(t) + ln cos(delta beta/2) (Jensen on the average q), so
     H >= delta^2 K2 with K2 = K + sec^delta beta A(t)(1 - delta^2 beta^2 kappa)  (K as in CF9). Printed: K2 >= 0 numerically.
ST2  t <= 1, PROVED for every delta <= 1/3 (paper): two sharper one-line facts,
       A(t) >= sin^2 beta/6  (y A(y) is the area under ln(1 + u^2)/2 >= u^2/(2(1 + y^2)) for u <= y),
       beta^2/sin^2 beta <= (1 + t^2)^(1/3)  ((sin x/x)^3 >= cos x: its derivative test is the weighted AM-GM
       (2/3)v + (1/3)v^(-2) >= 1),
     reduce K2/sin^2 beta >= 0 to Psi(t) = a t^(1+delta) + (1 - t^(2 delta))/(2 delta) + (1 - delta^2 beta^2 kappa)/6
       - kappa (1 + t^2)^(delta/2 + 1/3) >= 0. Every piece falls as delta grows, so delta = 1/3 decides; there, with
     u = t^(2/3), beta^2 <= t^2 and sqrt(1 + x) below its tangent at x = 1, Psi >= a cubic in u whose derivative has no
     real root (discriminant 6.25 - 6.31 < 0), so it falls and its smallest value, at u = 1, is 0.067.
ST3  t >= 1: K2/sin^2 beta has its smallest value 0.223 at t = 1 and rises (printed; 0.195 after the sharper beta bound), but the one-line bounds used for
     p <= 6/5 (2^(delta/2) for the secant power, the chord for arctan) close only to about p = 1.22; a clean global hand
     bound for this half is not found yet (kept miss).
ST4  no split at t = 1 (Dec 22, later): t = 1 is only where the one-line bounds switched, not a change of shape. Keeping
     sec^delta beta everywhere and using A/sin^2 beta >= 1/6, beta^2/sin^2 beta <= (1 + t^2)^(1/3) and beta <= pi/2 in the
     small delta^2 term, K2/(sin^2 beta sec^delta beta) >= Phi(t), one formula for every t > 0:
       Phi(t) = a t (t^2/(1 + t^2))^(delta/2) + (1 - t^(2 delta))/(2 delta) + (1 - delta^2 kappa pi^2/4)/6 - kappa (1 + t^2)^(1/3).
     Every piece falls as delta grows (for t > 1 the second piece is -(t^(2 delta) - 1)/(2 delta), which rises), so
     delta = 1/3 decides for every p <= 4/3. Printed: Phi at delta = 1/3 stays positive for t from 1e-4 to 1e4, smallest
     0.026 near t = 1.55. A hand proof of Phi >= 0 is the open step (numerical so far).
ST5  a sharper stretch term: A(t) >= (1 - arctan(t)/t)/2 (from ln(1 + x) >= x/(1 + x) inside the average), so
     A/sin^2 beta >= (1 - beta/t)(1 + t^2)/(2 t^2), which is 1/6 at t = 0 and 1/2 far out. With beta^2/sin^2 beta kept
     exact, the one global inequality at delta = 1/3 has smallest value 0.151 near t = 0.92 (printed), six times the
     room of ST4. Open: a hand proof. It mixes t^(2/3), (1 + t^2)^(1/6) and arctan t, and no single monotone or convex
     quantity has been found; closing it needs either a few cells with monotone pieces or a certified interval check.
mpmath, seconds; run by hand.
"""
import mpmath as mp

mp.mp.dps = 25


def parts(d):
    d = mp.mpf(d); p = 1 + d; c = mp.sin(mp.pi*d/2)
    return d, p, (c/d)*(1 - d/2), p*p/2 + d/(2*mp.pi)


def A(t): return mp.atan(t)/t + mp.log1p(t*t)/2 - 1


def K2_over_s2(t, d):
    d, p, a, kap = parts(d); b = mp.atan(t); s2 = t*t/(1 + t*t); sec = mp.sqrt(1 + t*t)
    K = a*t**p*s2 - sec**d*(s2*(t**(2*d) - 1)/(2*d) + b*b*kap)
    return (K + sec**d*A(t)*(1 - d*d*b*b*kap))/s2


def cubic_at_one_third(u):
    d, p, a, kap = parts(mp.mpf(1)/3); C = d*d*kap/6 + kap/(2*mp.sqrt(2))
    return -C*u**3 + a*u*u + (1 - u)/(2*d) + mp.mpf(1)/6 - kap*(mp.sqrt(2) - 1/(2*mp.sqrt(2)))


if __name__ == "__main__":
    T1 = [mp.mpf(i)/2000 for i in range(1, 2001)]; T2 = [mp.mpf(10)**(mp.mpf(e)/200) for e in range(0, 1601)]
    for d in ('0.2', '0.3', '0.3333333333333333'):
        print("ST1 delta %.3f: smallest K2/sin^2 beta on t <= 1: %.4f, on t >= 1: %.4f" % (float(d), min(K2_over_s2(t, d) for t in T1), min(K2_over_s2(t, d) for t in T2)))
    d, p, a, kap = parts(mp.mpf(1)/3); C = d*d*kap/6 + kap/(2*mp.sqrt(2))
    print("ST2 at delta = 1/3: cubic at u = 1: %.4f, at u = 0: %.4f; discriminant of its derivative: %.4f" % (cubic_at_one_third(1), cubic_at_one_third(0), (2*a)**2 - 4*(3*C)*(1/(2*d))))
    print("ST3 t >= 1 at delta = 1/3: values at t = 1, 1.5, 2, 5: " + "  ".join("%.3f" % K2_over_s2(mp.mpf(x), d) for x in (1, 1.5, 2, 5)))
    def Phi(t):
        return a*t*(t*t/(1 + t*t))**(d/2) + (1 - t**(2*d))/(2*d) + (1 - d*d*kap*mp.pi**2/4)/6 - kap*(1 + t*t)**(mp.mpf(1)/3)
    T = [mp.mpf(10)**(mp.mpf(e)/100) for e in range(-400, 401)]
    m = min((Phi(t), t) for t in T)
    print("ST4 at delta = 1/3: smallest Phi over t in [1e-4, 1e4]: %.4f at t = %.3f" % m)
    def Phi2(t):
        b = mp.atan(t); s2 = t*t/(1 + t*t); al = (1 - b/t)*(1 + t*t)/(2*t*t)
        return a*t*s2**(d/2) + (1 - t**(2*d))/(2*d) + al*(1 - d*d*b*b*kap) - kap*b*b/s2
    T = [mp.mpf(10)**(mp.mpf(e)/200) for e in range(-800, 801)]
    print("ST5 at delta = 1/3: smallest value over t in [1e-4, 1e4]: %.4f at t = %.3f" % min((Phi2(t), t) for t in T))
