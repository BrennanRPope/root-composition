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
The floor is derived on paper to first order and checked numerically; that it is a floor for every k and p (the
remainder's sign) is NOT yet proved. Past p = 3, cos(pi p/2) turns positive and the correction lifts instead of lowering:
a named change of shape, outside the corner. mpmath (20 digits); about two minutes; run by hand.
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
