"""jets.py: the jet solver, the smallest toolkit on the law (page 7.2.9).

A jet is one number that keeps every rung of a curve: its value, its rate, its rate of rate, ...
Here a jet of order n with step k is n + 1 samples of a curve taken k apart, written in Newton's
form:

    f(t) = c0 + c1*t + c2*t(t-k) + c3*t(t-k)(t-2k) + ...      (t = how far along)

so c[j] * j! is the j-th rung: the j-th difference quotient over the step k.  At k = 0 the samples
merge, t(t-k)... becomes t^j, and the jet is the Taylor jet: c[j] * j! is the j-th derivative.
The step k is the law's dial: one step of rate r has slope m = 1 + k*r, and two rates on one step
combine by r1 o_k r2 = r1 + r2 + k*r1*r2 (the product rule; see check J3).

Five operations and that's the kit:
    a + b, a - b, a * b        a ring (the samples multiply point by point)
    a / b                      exists unless b has a sample on the wall (a sample equal to 0)
    D(a)                       the rate: (f(t+k) - f(t))/k, and D(t^(j)) = j t^(j-1) exactly
    S(a)                       the sum back (inverse of D, starting at 0)
and one solver: solve(F, y0, n, k) finds the jet of y' = F(t, y) by y = y0 + S(F(t, y)), which
fixes one more rung each round. At k > 0 it is the step-by-step (Euler) answer; at k = 0 it is the
Taylor series. Same code, the dial decides.

Numbers can be int, Fraction, float or complex. Plain Python, no libraries.
"""
from fractions import Fraction
from math import comb, factorial


class Jet:
    __slots__ = ("c", "k")

    def __init__(self, coeffs, k=0):
        self.c = list(coeffs)
        self.k = k

    # -- making jets ----------------------------------------------------------------------
    @staticmethod
    def const(x, n, k=0):
        return Jet([x] + [0] * n, k)

    @staticmethod
    def var(n, k=0, x0=0):
        """The jet of t itself (the clock): x0 + 1*t."""
        return Jet([x0, 1] + [0] * (n - 1), k) if n >= 1 else Jet([x0], k)

    @staticmethod
    def from_samples(vals, k):
        """Newton's forward differences: samples f(0), f(k), ..., f(nk) -> coefficients."""
        d, out = list(vals), []
        for j in range(len(vals)):
            out.append(d[0] / (factorial(j) * k ** j) if j else d[0])
            d = [d[i + 1] - d[i] for i in range(len(d) - 1)]
        return Jet(out, k)

    @property
    def n(self):
        return len(self.c) - 1

    def _like(self, other):
        if isinstance(other, Jet):
            assert other.k == self.k and other.n == self.n, "jets must share step and order"
            return other
        return Jet.const(other, self.n, self.k)

    # -- reading jets ---------------------------------------------------------------------
    def at(self, t):
        """The curve's value at t (Horner's rule on the Newton form)."""
        s = 0
        for j in range(self.n, -1, -1):
            s = s * (t - j * self.k) + self.c[j]
        return s

    def samples(self):
        return [self.at(i * self.k) for i in range(self.n + 1)]

    def rungs(self):
        """value, rate, rate of rate, ...: c[j] * j!."""
        return [x * factorial(j) for j, x in enumerate(self.c)]

    # -- the ring -------------------------------------------------------------------------
    def __add__(self, o):
        o = self._like(o)
        return Jet([a + b for a, b in zip(self.c, o.c)], self.k)

    __radd__ = __add__

    def __neg__(self):
        return Jet([-a for a in self.c], self.k)

    def __sub__(self, o):
        return self + (-self._like(o))

    def __rsub__(self, o):
        return self._like(o) - self

    def __mul__(self, o):
        """t^(i) t^(j) = sum_l C(i,l) C(j,l) l! k^l t^(i+j-l): the l shared steps are the corners."""
        if not isinstance(o, Jet):
            return Jet([a * o for a in self.c], self.k)
        o = self._like(o)
        n, k, out = self.n, self.k, [0] * (self.n + 1)
        for i, a in enumerate(self.c):
            if a == 0:
                continue
            for j, b in enumerate(o.c):
                if b == 0:
                    continue
                for l in range(min(i, j) + 1):
                    m = i + j - l
                    if m <= n:
                        w = comb(i, l) * comb(j, l) * factorial(l)
                        out[m] += a * b * w * (k ** l if l else 1)
        return Jet(out, k)

    __rmul__ = __mul__

    def inv(self):
        """1/a. Solved rung by rung; rung m divides by the sample a(mk), so it fails only when a
        sample sits on the wall (is 0). At k = 0 only a(0) matters, as for Taylor series."""
        n, k = self.n, self.k
        b = [0] * (n + 1)
        one = Jet.const(1, n, k)
        for m in range(n + 1):
            pivot = self.at(m * k)
            if pivot == 0:
                raise ZeroDivisionError(f"sample {m} is on the wall (value 0)")
            b[m] = 0
            have = (self * Jet(b, k)).c[m]
            b[m] = (one.c[m] - have) / pivot
        return Jet(b, k)

    def __truediv__(self, o):
        if not isinstance(o, Jet):
            return Jet([a / o for a in self.c], self.k)
        return self * self._like(o).inv()

    def __rtruediv__(self, o):
        return self._like(o) * self.inv()

    def __pow__(self, p):
        r = Jet.const(1, self.n, self.k)
        for _ in range(p):
            r = r * self
        return r


def D(a):
    """The rate, one order down: D t^(j) = j t^(j-1), the power rule, exact at every step k."""
    return Jet([j * a.c[j] for j in range(1, a.n + 1)], a.k)


def S(a, c0=0):
    """The sum back, one order up: S t^(j) = t^(j+1)/(j+1); D(S(a)) = a."""
    return Jet([c0] + [x / (j + 1) for j, x in enumerate(a.c)], a.k)


def lower(a, n):
    """Keep the first n + 1 rungs (a jet of lower order)."""
    return Jet(a.c[: n + 1], a.k)


def raise_to(a, n):
    return Jet(a.c + [0] * (n - a.n), a.k)


def solve(F, y0, n, k=0, t0=0):
    """Jet of order n of y' = F(t, y), y(t0) = y0. y0 may be a list (a system).
    One rule: y <- y0 + S(F(t, y)); each round fixes one more rung. Exact rationals in, exact out."""
    system = isinstance(y0, (list, tuple))
    ys0 = list(y0) if system else [y0]
    ys = [Jet.const(v, 0, k) for v in ys0]
    for m in range(1, n + 1):
        t = Jet.var(m - 1, k, t0)
        yl = [raise_to(lower(y, m - 1), m - 1) for y in ys]
        f = F(t, yl if system else yl[0])
        f = f if system else [f]
        ys = [S(fi, v) for fi, v in zip(f, ys0)]
    return ys if system else ys[0]


# -- every elementary function is one more small equation -----------------------------------
# At k = 0, f(a) for a jet a is found by the same rule as solve: f(a) = f(a0) + S(f'(a) * Da), where
# f' is written in terms of f itself (exp' = exp, log' = 1/x, ...). At k > 0 a jet is its samples,
# so f just acts on each sample.
import math as _m


def _fix(a, y0, step):
    n = a.n
    y = Jet.const(y0, n, a.k)
    for _ in range(n):
        y = S(step(lower(y, n - 1)), y0)
    return y


def _pointwise(f, a):
    return Jet.from_samples([f(s) for s in a.samples()], a.k)


def exp(a):
    if a.k:
        return _pointwise(_m.exp, a)
    return _fix(a, _m.exp(a.c[0]), lambda y: D(a) * y)


def log(a):
    if a.k:
        return _pointwise(_m.log, a)
    return S(D(a) / lower(a, a.n - 1), _m.log(a.c[0]))


def sqrt(a):
    if a.k:
        return _pointwise(_m.sqrt, a)
    return exp(log(a) / 2)              # sqrt' = sqrt/(2x), solved through exp and log


def atan(a):
    if a.k:
        return _pointwise(_m.atan, a)
    al = lower(a, a.n - 1)
    return S(D(a) / (1 + al * al), _m.atan(a.c[0]))


def sincos(a):
    if a.k:
        return _pointwise(_m.sin, a), _pointwise(_m.cos, a)
    n, da = a.n, D(a)
    s, c = Jet.const(_m.sin(a.c[0]), n, 0), Jet.const(_m.cos(a.c[0]), n, 0)
    for _ in range(n):
        s, c = (S(da * lower(c, n - 1), _m.sin(a.c[0])), S(-(da * lower(s, n - 1)), _m.cos(a.c[0])))
    return s, c


def sin(a):
    return sincos(a)[0]


def cos(a):
    return sincos(a)[1]


def integrate(f, lo, hi, n=16, pieces=8):
    """The integral is the equation F' = f, F(lo) = 0, so: centre a jet of x on each piece, take
    f of it, sum back with S, read it off at the piece's end, and carry on. Smooth f only."""
    h, total = (hi - lo) / pieces, 0.0
    for i in range(pieces):
        x = Jet.var(n, 0, lo + i * h)
        total += S(f(x)).at(h)
    return total


# -- the law's steps: one step of rate lam with dial k -----------------------------------
def law(a, b, k):
    return a + b + k * a * b


def law_inv(a, k):
    """The way back (the div-minus): a o_k law_inv(a) = 0, except on the wall a = -1/k."""
    return -a / (1 + k * a)


def forward(lam, k):
    """Explicit step: y(t+k) = m y(t) with m = 1 + k*lam (the lift)."""
    return 1 + k * lam


def backward(lam, k):
    """Implicit step: y(t) = y(t+k) - k*lam*y(t+k). Its slope is the lift of the law's inverse of -lam."""
    return 1 + k * law_inv(-lam, k)


def symmetric(lam, k):
    """Half a step forward, then half a step backward: (1 + k lam/2)/(1 - k lam/2)."""
    return forward(lam, k / 2) * backward(lam, k / 2)


if __name__ == "__main__":
    # exponential growth, y' = y: Taylor rungs at k = 0, Euler samples at k = 1/4
    print("k=0   rungs:", solve(lambda t, y: y, Fraction(1), 5).rungs())
    j = solve(lambda t, y: y, Fraction(1), 4, Fraction(1, 4))
    print("k=1/4 samples:", j.samples(), "= (5/4)^i")
