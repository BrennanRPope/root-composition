"""Fermat quotient and the first Witt step (page 7.4.7): checks.  Run: python3 checks.py  (writes checks_output.txt)

Whole numbers only, plain Python.
1. Little Fermat lands a^(p-1) on a slope of dial p: a^(p-1) = 1 + p q(a), every prime p < 60, every a < 300 it
   doesn't divide.
2. The Fermat quotient composes on dial p: q(ab) = q(a) o_p q(b) exactly as whole numbers, not only mod p.
3. Wieferich bases (q(a) divisible by p) are closed under product, every prime p < 30, a, b < 2000.
4. The second quotient (a^(p(p-1)) - 1)/p^2 composes on dial p^2, primes p < 20.
5. Witt vectors of length 2: the first ghost component x0^p + p x1 is multiplicative under the Witt product
   (x0 y0, x0^p y1 + y0^p x1 + p x1 y1), and two vectors with the same x0 and the same ghost are equal.
6. One-units (1, x) multiply as dial p: (1, x)(1, y) = (1, x o_p y), and their ghost is the slope 1 + p x.
7. A whole number a sits in the Witt vectors as (a, -a q(a)) up to its Teichmuller part, exactly: its ghost
   a^p + p(-a q(a)) = a. We check a^p - p a q(a) = a for every prime p < 40 and a < 500 prime to p.
8. The carry: ((x+y)^n - x^n - y^n)/n is a whole number for every prime n < 60 and every x, y < 12, and fails for
   some x, y < 12 at every composite n < 40.
"""
from math import gcd

out = []; npass = ntot = 0
def rep(name, ok, extra=""):
    global npass, ntot
    ntot += 1; npass += bool(ok)
    line = ("PASS " if ok else "FAIL ") + name + (("   " + extra) if extra else "")
    print(line); out.append(line)
circ = lambda k, a, b: a + b + k*a*b
isprime = lambda n: n >= 2 and all(n % d for d in range(2, int(n**0.5) + 1))
primes = [p for p in range(2, 60) if isprime(p)]
q = lambda p, a: (a**(p - 1) - 1)//p

# 1
ok = all(a**(p - 1) == 1 + p*q(p, a) for p in primes for a in range(1, 300) if a % p)
rep("1 a^(p-1) = 1 + p q(a) for every prime p < 60 and a < 300 it doesn't divide", ok)
# 2
ok = all(q(p, a*b) == circ(p, q(p, a), q(p, b)) for p in primes[:10] for a in range(1, 120) if a % p for b in range(1, 120) if b % p)
rep("2 q(ab) = q(a) o_p q(b) exactly, primes p < 30, a, b < 120", ok, "example p=5: q(2)=%d, q(3)=%d, q(6)=%d = 3 + 16 + 5*3*16" % (q(5, 2), q(5, 3), q(5, 6)))
# 3
ok = True; found = {}
for p in [p for p in primes if p < 30]:
    W = [a for a in range(1, 2000) if a % p and q(p, a) % p == 0]
    found[p] = W[:4]
    Ws = set(W)
    ok &= all((a*b) in Ws for a in W for b in W if a*b < 2000)
rep("3 Wieferich bases are closed under product (p < 30, below 2000)", ok, "first ones: " + "; ".join("p=%d: %s" % (p, found[p]) for p in (2, 3, 5, 7)))
# 4
q2 = lambda p, a: (a**(p*(p - 1)) - 1)//(p*p)
ok = all(a**(p*(p - 1)) == 1 + p*p*q2(p, a) and q2(p, a*b) == circ(p*p, q2(p, a), q2(p, b))
         for p in [p for p in primes if p < 20] for a in range(1, 40) if a % p for b in range(1, 40) if b % p)
rep("4 the second quotient composes on dial p^2 (p < 20, a, b < 40)", ok)
# 5
ghost = lambda p, x: x[0]**p + p*x[1]
wprod = lambda p, x, y: (x[0]*y[0], x[0]**p*y[1] + y[0]**p*x[1] + p*x[1]*y[1])
R = range(0, 9)
ok = all(ghost(p, wprod(p, (a, b), (c, d))) == ghost(p, (a, b))*ghost(p, (c, d)) for p in primes[:6] for a in R for b in R for c in R for d in R)
ok &= all(((a, b) == (a, d)) == (ghost(p, (a, b)) == ghost(p, (a, d))) for p in primes[:6] for a in R for b in R for d in R)
rep("5 ghost x0^p + p x1 is multiplicative under the Witt product; same x0 and same ghost means same vector", ok)
# 6
ok = all(wprod(p, (1, x), (1, y)) == (1, circ(p, x, y)) and ghost(p, (1, x)) == 1 + p*x for p in primes[:8] for x in range(30) for y in range(30))
rep("6 one-units multiply as dial p: (1, x)(1, y) = (1, x o_p y), ghost = slope 1 + p x", ok)
# 7
ok = all(a**p - p*a*q(p, a) == a for p in primes if p < 40 for a in range(1, 500) if a % p)
rep("7 the whole number a has ghost a^p + p(-a q(a)) = a: its Witt coordinate is -a q(a) (p < 40, a < 500)", ok)
# 8
carry_ok = lambda n: all(((x + y)**n - x**n - y**n) % n == 0 for x in range(12) for y in range(12))
okp = all(carry_ok(p) for p in primes)
comps = [n for n in range(4, 40) if not isprime(n)]
okc = all(not carry_ok(n) for n in comps)
rep("8 the Witt carry ((x+y)^n - x^n - y^n)/n is whole for every prime n < 60 and breaks for every composite n < 40", okp and okc,
    "at n = 4, x = y = 1: 2^4 - 2 = 14, not a multiple of 4")
out.append("%d of %d checks pass" % (npass, ntot))
print(out[-1])
open(__file__.replace("checks.py", "checks_output.txt"), "w").write("\n".join(out) + "\n")
