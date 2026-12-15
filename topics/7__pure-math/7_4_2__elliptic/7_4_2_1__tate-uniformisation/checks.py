"""Tate's uniformisation, step 1 (page 7.4.2.1): checks.  Run: python3 checks.py  (writes checks_output.txt)

1. u dX/du = X + 2Y in Q(u)[[q]] up to q^N (the identity the Lean file proves term by term).
2. The same series satisfy the Tate curve's equation up to q^N (they are the FLT project's X, Y).
3. The per-divisor identities d*d = d + 2C(d,2), (-d)*d = d - 2C(d+1,2), 0 = -2d + 2d for d <= 200.
4. The goal, numerically: at sample q, u, v with |q| < |u|, |v|, |uv| < 1, the chord rule on the
   curve takes phi(u) and phi(v) to phi(uv). This is the homomorphism step still to be proved.
5. Step 2, the operation's half (TateFormalLogarithm and the candidate field InvariantDerivative): for symbolic k,
   (a) the invariant derivative (1 + k a) d/da commutes with composing by b, on a general polynomial of degree 6;
   (b) the helix lift log(1 + k a)/k has coefficients (-k)^n/(n + 1) and invariant derivative 1, through a^12.
"""
import sympy as sp
import mpmath as mp

out = []
npass = ntot = 0
def rep(name, ok, extra=""):
    global npass, ntot
    ntot += 1; npass += bool(ok)
    line = ("PASS " if ok else "FAIL ") + name + (("   " + extra) if extra else "")
    print(line); out.append(line)

u, q = sp.symbols('u q')
N = 7
sig = lambda k, n: sum(d**k for d in sp.divisors(n))
X = u/(1-u)**2 + sum(q**n*sum(d*(u**d + u**-d - 2) for d in sp.divisors(n)) for n in range(1, N))
Y = u**2/(1-u)**3 + sum(q**n*sum(sp.binomial(d, 2)*u**d - sp.binomial(d+1, 2)*u**-d + d
                                 for d in sp.divisors(n)) for n in range(1, N))
rep("1 u dX/du = X + 2Y through q^%d" % (N-1), sp.simplify(u*sp.diff(X, u) - X - 2*Y) == 0)

s3 = sum(sig(3, n)*q**n for n in range(1, N)); s5 = sum(sig(5, n)*q**n for n in range(1, N))
a4 = -5*s3; a6 = -(5*s3 + 7*s5)/12
F = sp.expand((Y**2 + X*Y - X**3 - a4*X - a6)*(1-u)**6*u**(3*N))
F = sum(F.coeff(q, n)*q**n for n in range(N))
rep("2 Y^2 + XY = X^3 + a4 X + a6 through q^%d" % (N-1), sp.simplify(F) == 0)

C2 = lambda d: d*(d-1)//2
ok3 = all(d*d == d + 2*C2(d) and -d*d == d - 2*C2(d+1) and 0 == -2*d + 2*d for d in range(0, 201))
rep("3 per-divisor identities for d = 0..200", ok3)

mp.mp.dps = 40
def phi(uu, qq, M=60):
    Xs = sum(qq**n*uu/(1-qq**n*uu)**2 for n in range(-M, M+1)) - 2*sum(n*qq**n/(1-qq**n) for n in range(1, M))
    Ys = sum((qq**n*uu)**2/(1-qq**n*uu)**3 for n in range(-M, M+1)) + sum(n*qq**n/(1-qq**n) for n in range(1, M))
    return Xs, Ys
def coeffs(qq, M=60):
    S3 = sum(n**3*qq**n/(1-qq**n) for n in range(1, M)); S5 = sum(n**5*qq**n/(1-qq**n) for n in range(1, M))
    return -5*S3, -(5*S3 + 7*S5)/12
worst_on = worst_add = mp.mpf(0)
for qq, uu, vv in [(mp.mpf('0.01'), mp.mpf('0.3'), mp.mpf('0.5')),
                   (mp.mpf('-0.002'), mp.mpf('0.7'), mp.mpf('-0.4')),
                   (mp.mpf('0.05'), mp.mpf('-0.6'), mp.mpf('0.9'))]:
    A4, A6 = coeffs(qq)
    x1, y1 = phi(uu, qq); x2, y2 = phi(vv, qq); x3, y3 = phi(uu*vv, qq)
    for (x, y) in [(x1, y1), (x2, y2), (x3, y3)]:
        worst_on = max(worst_on, abs(y**2 + x*y - x**3 - A4*x - A6))
    lam = (y2 - y1)/(x2 - x1); nu = y1 - lam*x1
    xs = lam**2 + lam - x1 - x2; ys = -(lam + 1)*xs - nu
    worst_add = max(worst_add, abs(xs - x3), abs(ys - y3))
rep("4a phi(u), phi(v), phi(uv) lie on E_q at 3 sample (q, u, v)", worst_on < mp.mpf('1e-30'), "max error %s" % mp.nstr(worst_on, 3))
rep("4b chord rule: phi(u) + phi(v) = phi(uv) at the same samples (the step still to prove)",
    worst_add < mp.mpf('1e-30'), "max error %s" % mp.nstr(worst_add, 3))

a, b, k, x = sp.symbols('a b k x')
cs = sp.symbols('c0:7')
f = sum(c*x**i for i, c in enumerate(cs))
D = lambda expr, var: (1 + k*var)*sp.diff(expr, var)
lhs = D(f.subs(x, a + b + k*a*b), a)
rhs = D(f, x).subs(x, a + b + k*a*b)
rep("5a invariant derivative commutes with composition (degree 6, symbolic k)", sp.expand(lhs - rhs) == 0)
M = 12
L = sp.series(sp.log(1 + k*a)/k, a, 0, M + 1).removeO()
okc = all(sp.simplify(L.coeff(a, n + 1) - (-k)**n/(n + 1)) == 0 for n in range(M)) and L.coeff(a, 0) == 0
DL = sp.expand((1 + k*a)*sp.diff(L, a))
okd = all(sp.simplify(DL.coeff(a, n) - (1 if n == 0 else 0)) == 0 for n in range(M))
rep("5b helix lift: coefficients (-k)^n/(n+1) and invariant derivative 1 through a^%d" % M, okc and okd)

line = "%d of %d checks pass" % (npass, ntot)
print(line); out.append(line)
open(__file__.replace("checks.py", "checks_output.txt"), "w").write("\n".join(out) + "\n")
