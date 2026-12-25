#!/usr/bin/env python3
"""Checks for 4.1.5, the speed ruler.

Numeric mirrors of lean-causal-composition/CausalComposition/Topics/Lean_4_1_5__SpeedRuler.lean, in exact fractions
(no floats in any verdict). These are evidence, not proofs; the Lean file holds the proofs.
A value of the plane is a pair (x, y) = x + y*u, x ticks of the clock and y cells of the ruler, and the
move u has u*u = p*u + q.
"""
from fractions import Fraction as Fr
import itertools, random

random.seed(415)
results = []
def check(name, ok):
    results.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + name)

def pmul(p, q, a, b):
    return (a[0]*b[0] + q*a[1]*b[1], a[0]*b[1] + a[1]*b[0] + p*a[1]*b[1])
def psize(p, q, a):
    return a[0]*a[0] + p*a[0]*a[1] - q*a[1]*a[1]
def mirror(p, a):
    return (a[0] + p*a[1], -a[1])
def speed(a):
    return a[1] / a[0]
def rnd(lo=-9, hi=9):
    return Fr(random.randint(lo, hi), random.randint(1, 7))
def rv():
    while True:
        v = (rnd(), rnd())
        if v[0] != 0:
            return v

planes = [(Fr(0), Fr(1)), (Fr(0), Fr(0)), (Fr(0), Fr(-1)), (Fr(1), Fr(1)), (Fr(-2), Fr(3)), (Fr(1, 2), Fr(-5, 3))]

# ---------- A. a change of frame that can't tell the zero is a multiplication ----------
# Any straight (linear) rule T on pairs is a 2 x 2 table; asking T(c*v) = c*T(v) for the two basis values c
# leaves exactly the tables of multiplications.
ok = True
for p, q in planes:
    for _ in range(40):
        z = rv()
        T = lambda v: pmul(p, q, v, z)
        c, v = rv(), rv()
        ok &= T(pmul(p, q, c, v)) == pmul(p, q, c, T(v))
        ok &= T(v) == pmul(p, q, v, T((Fr(1), Fr(0))))
check("A1 multiplying by a value commutes with moving the zero, and is fixed by where the tick goes", ok)

# a rule that is not a multiplication fails the test: the mirror (time reversal up to sign), a shear
ok = True
for p, q in planes[:3]:
    c, v = (Fr(1), Fr(2)), (Fr(3), Fr(1))
    ok &= mirror(p, pmul(p, q, c, v)) != pmul(p, q, c, mirror(p, v))
check("A2 the mirror is straight but can tell the zero (it is not a change of frame)", ok)

ok = True
for p, q in planes:
    for _ in range(40):
        z, w, v = rv(), rv(), rv()
        ok &= pmul(p, q, pmul(p, q, v, z), w) == pmul(p, q, v, pmul(p, q, z, w))
        if psize(p, q, z) != 0:
            m = mirror(p, z); n = psize(p, q, z)
            ok &= pmul(p, q, pmul(p, q, v, z), (m[0]/n, m[1]/n)) == v
check("A3 changes chain by multiplying their values, and are undone by the mirror over the size", ok)

# ---------- B. the ruler ----------
ok = True
for p, q in planes:
    for _ in range(60):
        z, w = rv(), rv()
        v1, v2 = speed(z), speed(w)
        zw = pmul(p, q, z, w)
        if 1 + q*v1*v2 != 0:
            ok &= speed(zw) == (v1 + v2 + p*v1*v2) / (1 + q*v1*v2)
        t = rnd()
        line = pmul(p, q, (t, Fr(0)), z)
        ok &= line[1] == speed(z) * line[0]
        r = Fr(random.randint(1, 9), random.randint(1, 5))
        ok &= speed((r*z[0], r*z[1])) == speed(z)
check("B1 speeds chain as (v + w + p v w)/(1 + q v w); the turned clock lies on x = v t; units drop out", ok)

ok = all(speed(pmul(Fr(0), Fr(0), z, w)) == speed(z) + speed(w) for z, w in [(rv(), rv()) for _ in range(40)])
check("B2 on the dual plane (q = 0) speeds add: Galileo", ok)

ok = True
for _ in range(40):
    z = rv()
    ok &= speed(mirror(Fr(0), z)) == -speed(z)
    p = Fr(random.randint(1, 5), 3)
    if 1 + p*speed(z) != 0 and mirror(p, z)[0] != 0:
        ok &= speed(mirror(p, z)) == -speed(z) / (1 + p*speed(z))
check("B3 the undo runs at -v when p = 0, and at -v/(1 + p v) otherwise", ok)

ok = True
for p, q in planes:
    s = lambda v: (v[0] + p/2*v[1], v[1])
    for _ in range(30):
        a, b = rv(), rv()
        ok &= s(pmul(p, q, a, b)) == pmul(Fr(0), q + p*p/4, s(a), s(b))
    ok &= s((Fr(1), Fr(0))) == (Fr(1), Fr(0))
check("B4 setting the far clocks again turns any plane into one with p = 0 and leaves the clock's direction", ok)

# ---------- C. walls ----------
ok = True
for c in [Fr(1), Fr(3), Fr(2, 5)]:
    q = 1 / (c*c)
    for _ in range(60):
        z, w = rv(), rv()
        ok &= (speed(z)**2 == c*c) == (psize(0, q, z) == 0)
        ok &= (speed(z)**2 < c*c) == (psize(0, q, z) > 0)
    for sgn in (1, -1):
        light = (Fr(1), sgn*c)
        for _ in range(30):
            w = rv()
            lw = pmul(0, q, light, w)
            if lw[0] != 0:
                ok &= speed(lw) == sgn*c
check("C1 at p = 0, q = 1/c^2: speed c is size zero, slower is positive size, and light stays light", ok)

ok = True
for _ in range(200):
    z, w = rv(), rv()
    if psize(0, 1, z) > 0 and psize(0, 1, w) > 0:
        zw = pmul(0, 1, z, w)
        ok &= psize(0, 1, zw) > 0 and speed(zw)**2 < 1
check("C2 slower chained with slower is slower", ok)

pts = [(Fr(x), Fr(y)) for x in range(-5, 6) for y in range(-5, 6)]
ok = all(z[0] == 0 for z in pts if psize(0, 0, z) == 0) and all(z == (0, 0) for z in pts if psize(0, -1, z) == 0)
check("C3 no wall with a clock part on the dual plane, none at all on the complex plane", ok)

# ---------- D. the dial ----------
ok = True
for c in [Fr(1), Fr(3), Fr(2, 5)]:
    q = 1 / (c*c)
    plus = lambda z: z[0] + z[1]/c
    minus = lambda z: z[0] - z[1]/c
    lift = lambda z: plus(z) / minus(z)
    circK = lambda k, a, b: a + b + k*a*b
    for _ in range(60):
        z, w = rv(), rv()
        if minus(z) == 0 or minus(w) == 0 or lift(z) == -1:
            continue
        zw = pmul(0, q, z, w)
        ok &= plus(zw) == plus(z)*plus(w) and minus(zw) == minus(z)*minus(w)
        ok &= psize(0, q, z) == plus(z)*minus(z)
        ok &= lift(zw) == lift(z)*lift(w)
        for k in [Fr(1), Fr(-2), Fr(1, 3)]:
            ok &= (lift(zw) - 1)/k == circK(k, (lift(z) - 1)/k, (lift(w) - 1)/k)
            a = (lift(z) - 1)/k
            ok &= speed(z) == c * (k*a) / (2 + k*a)
        ok &= speed(z) == c * (lift(z) - 1) / (lift(z) + 1)
check("D1 the lift (forward stretch over backward) multiplies; its element composes by the operation on any dial; v = c (s - 1)/(s + 1)", ok)

# ---------- E. the clock ----------
ok = True
for c in [Fr(1), Fr(3)]:
    q = 1 / (c*c)
    for D in [Fr(2), Fr(7, 5), Fr(1, 3), Fr(5)]:
        z = ((D*D + 1)/(2*D), c*(D*D - 1)/(2*D))
        ok &= psize(0, q, z) == 1
        ok &= (1/z[0])**2 == 1 - q*speed(z)**2
        ok &= 1/z[0] == 2*D/(D*D + 1)
        ok &= z[0] + z[1]/c == D
        ok &= (z[0] + z[1]/c)/(z[0] - z[1]/c) == D*D
        for E in [Fr(3), Fr(1, 2)]:
            w = ((E*E + 1)/(2*E), c*(E*E - 1)/(2*E))
            DE = D*E
            ok &= pmul(0, q, z, w) == ((DE*DE + 1)/(2*DE), c*(DE*DE - 1)/(2*DE))
        d = rv()
        ok &= psize(0, q, pmul(0, q, d, z)) == psize(0, q, d)
check("E1 size-one turns: rate^2 = 1 - v^2/c^2, rate 2D/(D^2 + 1), lift D^2, they chain by D E and keep the interval", ok)

# no time direction: a family closed under chaining and mirror, with only the identity at rest, has size 1.
# The one-wall family x + y = 1 chains, holds only the identity at rest, and has a member of size 3.
fam = [(Fr(2), Fr(-1)), (Fr(3), Fr(-2)), (Fr(1, 2), Fr(1, 2))]
ok = all(a[0] + a[1] == 1 for a in fam)
ok &= all(sum(pmul(0, 1, a, b)) == 1 for a in fam for b in fam)
ok &= psize(0, 1, fam[0]) == 3 and sum(mirror(0, fam[0])) != 1
check("E2 the one-wall family chains and keeps rest fixed, yet has size 3: it is not closed under time reversal", ok)

ok = True
for _ in range(40):
    z, v = rv(), rv()
    rev = lambda a: (-a[0], a[1])
    ok &= rev(pmul(0, 1, rev(v), z)) == pmul(0, 1, v, mirror(0, z))
    ok &= pmul(0, 1, z, mirror(0, z)) == (psize(0, 1, z), 0)
check("E3 the time-reverse of a turn is the turn by its mirror; a value times its mirror is its size", ok)

# ---------- F. the answer sheet's names ----------
ray = lambda D: (D*D + 1, D*D - 1)
ok = speed(ray(Fr(2))) == Fr(3, 5) and speed(ray(Fr(4))) == Fr(15, 17) and speed(ray(Fr(7, 5))) == Fr(12, 37)
ok &= speed(ray(Fr(0))) == -1 and psize(0, 1, ray(Fr(0))) == 0
for D, E in itertools.product([Fr(0), Fr(1, 2), Fr(2), Fr(7, 5)], repeat=2):
    r = pmul(0, 1, ray(D), ray(E)); t = ray(D*E)
    ok &= r == (2*t[0], 2*t[1]) and psize(0, 1, ray(D)) == 4*D*D
check("F1 rays: 3/5 and 3/5 chain to 15/17, D = 7/5 moves at 12/37, D = 0 is light, rays chain by D E", ok)

print(f"{sum(results)} of {len(results)} checks pass")
raise SystemExit(0 if all(results) else 1)
