"""The corner p = a = 1 seen through the zeros of F (Dec 18, 2026): they touch the real line and leave it at second order.

F(s) = p int_0^1 (1-x^p)^(a-1) x^(p-1) e^{isp(x-1)} dx at a = p (as gamma_two_circles.py). At p = 1, F = (1 - e^{-is})/(is):
its zeros are s = 2 pi k (k != 0), simple, on the real line, with F'(2 pi k) = 1/(2 pi k), a real number.
CZ1  first order, exact on paper: with delta = p - 1, the zero moves by s1 = dS/dp = -(2 pi k - 2 Si(2 pi k)), a REAL number.
     Reason: dF/dp at p = 1 is int [1 + log x + log(1-x) + is(x-1)] e^{is(x-1)} dx; at s = 2 pi k the bracket's
     log part is mirror-symmetric under x <-> 1 - x (the two ends of the p = 1 integrand are equal), so only cos(2 pi k x)
     survives, and the other two terms give 0 and 1. So F_p is real, F_s is real, and the zero slides along the line.
     Checked here by numerical differentiation (agreement to 1e-9 or better).
CZ2  second order, numerical: Im S = c_k delta^2 + ..., c_k from the second-order formula
     s2 = -(F_pp + 2 F_ps s1 + F_ss s1^2)/(2 F_s); c_k is positive for every k tried and climbs toward 1
     (0.827 at k = 1, 0.901 at 2, 0.977 at 10, 0.997 at 80). Same sign for p a little below 1: the zero touches the
     line at p = 1 and turns back, like the Kummer corner's (p - 1)^2/2.
CZ3  continuation, numerical: following each zero (k = 1, 2, 5, 10) in steps of p, Im S / delta^2 stays positive
     from p = 0.98 out to p = 1.5 (it falls slowly, to about 0.5 at p = 1.5), so the zeros near the real line move off
     it, upward, over the whole stretch where the circle tests are thin (they have room from p = 1.1 on).
CZ4  the height they climb to, exact far out: the two end waves of F have equal powers at a = p, and the far one is
     smaller by p^(1-p) (Watson's lemma at each end) and carries e^{-isp}; they cancel only where
     p^(1-p) e^{p Im s} = 1, at the balance height h(p) = (p - 1) ln p / p. h(p) >= 0 for every p and is 0 only at
     p = 1, where it is (p - 1)^2 to leading order: this is why c_k -> 1. Printed: Im S / h(p) for the followed zeros,
     which barely moves with p and climbs toward 1 with k (0.82 to 0.90 at k = 1, 0.98 to 0.99 at k = 10).
mpmath (25 digits); about four minutes; run by hand. CZ1 is a paper proof; CZ2 and CZ3 are numerical.
"""
import mpmath as mp

mp.mp.dps = 25


def F(p, s):
    P = mp.mpf(p); q = P - 1; n = 5 + int(abs(mp.re(s))*P/20)
    return P*mp.quad(lambda x: mp.exp(q*mp.log1p(-x**P))*x**(P-1)*mp.exp(1j*s*P*(x-1)), mp.linspace(0, 1, n))


def s1_exact(k): s0 = 2*mp.pi*k; return -(s0 - 2*mp.si(s0))


def orders(k):
    s0 = 2*mp.pi*k; h, h2 = mp.mpf('1e-8'), mp.mpf('1e-6')
    Fs = mp.diff(lambda s: F(1, s), s0, h=h); Fp = mp.diff(lambda p: F(p, s0), 1, h=h)
    Fpp = mp.diff(lambda p: F(p, s0), 1, 2, h=h2); Fss = mp.diff(lambda s: F(1, s), s0, 2, h=h2)
    Fps = mp.diff(lambda p, s: F(p, s), (1, s0), (1, 1), h=h2)
    s1 = -Fp/Fs; s2 = -(Fpp + 2*Fps*s1 + Fss*s1**2)/(2*Fs)
    return k, s1, s2


def follow(k, P=(0.98, 1.005, 1.02, 1.05, 1.1, 1.2, 1.3, 1.4, 1.5)):
    out = []; z = None
    for p in P:
        d = mp.mpf(p) - 1
        guess = mp.mpc(2*mp.pi*k + d*s1_exact(k), 0.9*d**2) if z is None or p < 1.01 else z
        if z is not None and p >= 1.01:  # small steps from the last zero
            pl = out[-1][0]
            for t in (0.25, 0.5, 0.75):
                z = mp.findroot(lambda s: F(pl + t*(p - pl), s), z, tol=1e-20, verify=False)
            guess = z
        z = mp.findroot(lambda s: F(p, s), guess, tol=1e-20, verify=False)
        out.append((p, z))
    return k, out


if __name__ == "__main__":
    K = [1, 2, 3, 5, 10, 20, 40, 80]
    O = [orders(k) for k in K]; Z = [follow(k) for k in (1, 2, 5, 10)]
    print("CZ1  first-order shift s1: numerical derivative vs -(2 pi k - 2 Si(2 pi k))")
    for k, s1, _ in O:
        print("  k %3d  s1 %.10f  exact %.10f  |Im s1| %.1e" % (k, mp.re(s1), s1_exact(k), abs(mp.im(s1))))
    print("CZ2  second-order lift c_k = Im s2 (zero at 2 pi k + s1 delta + s2 delta^2 + ...)")
    print("  " + "  ".join("k=%d %.4f" % (k, mp.im(s2)) for k, _, s2 in O))
    print("CZ3  the zero followed in p: Im S / (p - 1)^2")
    for k, out in Z:
        print("  k %2d  " % k + "  ".join("p %.4g: %.3f" % (p, mp.im(z)/(mp.mpf(p) - 1)**2) for p, z in out))
    print("CZ4  the same zeros against the balance height: Im S / ((p - 1) ln p / p)")
    for k, out in Z:
        print("  k %2d  " % k + "  ".join("p %.4g: %.3f" % (p, mp.im(z)/((mp.mpf(p) - 1)*mp.log(p)/p)) for p, z in out))
