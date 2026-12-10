"""Lee-Yang l^p, chain form: the one-hump inequality (link 1), Dec 10, 2026.

Link 1 needed two inequalities at rho_e = log(1 + q/(C + sS))/C:
  (i)  |Im u(rho_e)| <= pi,      (ii)  tau_bound <= pi - eps,
with tau_bound = Delta (lam_e - 1) + min((lam_e - 1) L Delta/4, zeta(3) T^3), T = Delta/L = tan|theta|.
Proof on paper (README, "The one-hump inequality"):
  0. q drops out: with X = q/|1+is| and phi = atan s, w = e^{u*} = 1 + X e^{-i phi}; write a = X cos phi, y = X sin phi.
  1. eps <= Delta  (from log rho <= rho - 1 and sin D <= D).
  2. X/cos(eps) = (a^2 + y^2) sqrt(1+T^2)/(a + yT) <= y sqrt(1+T^2)/T, because aT <= y.
  3. So |Im u(rho_e)| <= h(T, y) = T log(1 + y sqrt(1 + T^-2)), increasing in T and y,
     and T <= tau(y) = 2 atan(y)/log(1+y^2), which decreases. So |Im u(rho_e)| <= H(y) = h(tau(y), y),
     the value on the edge phi = pi/2.
  4. H(y) < 2 for every y > 0: by hand for y <= 1/10 and y >= e^6, and on [1/10, e^6] by cells
     [y1, y2] with H <= h(tau(y1), y2) (interval arithmetic, mpmath.iv).
  5. min((lam_e-1) L Delta/4, zeta(3) T^3) < 0.95, so tau_bound + eps <= |Im u| + 0.95 < 2.95 < pi.
This script checks steps 0-3 and 5 on random points, proves step 4's small-y piece with exact fractions,
certifies the middle cells, and checks the large-y constant.
"""
import random
from fractions import Fraction as Fr
import mpmath as mp

random.seed(1)
mp.mp.dps = 60
z3 = mp.zeta(3)

# ---- 0-3, 5: random checks against the original definitions in (q, s)
worst = dict(q_free=0, eps_minus_D=-1, aT_minus_y=-1, imu_over_H=0, M=0, total=0, imu=0)
for _ in range(20000):
    q = mp.mpf(10) ** random.uniform(-3, 12)
    s = mp.mpf(10) ** random.uniform(-6, 15)
    us = mp.log(1 + q / (1 + 1j * s)); R = abs(us); L = mp.re(us); D = -mp.im(us)
    C = L / R; S = D / R; th = mp.atan2(-D, L); eps = th + mp.atan(s); T = D / L
    rhoe = mp.log(1 + q / (C + s * S)) / C; le = rhoe / R; imu = rhoe * S
    M = min((le - 1) * L * D / 4, z3 * T ** 3); tb = D * (le - 1) + M
    X = q / abs(1 + 1j * s); ph = mp.atan(s); a = X * mp.cos(ph); y = X * mp.sin(ph)
    w = 1 + X * mp.exp(-1j * ph)
    worst['q_free'] = max(worst['q_free'], abs(mp.log(w) - us) / R)
    worst['eps_minus_D'] = max(worst['eps_minus_D'], eps - D)
    worst['aT_minus_y'] = max(worst['aT_minus_y'], (a * T - y) / y)
    tau = 2 * mp.atan(y) / mp.log1p(y ** 2)
    H = tau * mp.log(1 + y * mp.sqrt(1 + tau ** -2))
    worst['imu_over_H'] = max(worst['imu_over_H'], imu / H)
    worst['M'] = max(worst['M'], M); worst['total'] = max(worst['total'], tb + eps)
    worst['imu'] = max(worst['imu'], imu)
print('0. u* from (X, phi) vs from (q, s): max relative difference =', mp.nstr(worst['q_free'], 3))
print('1. eps - Delta: max =', mp.nstr(worst['eps_minus_D'], 4), '(need <= 0)')
print('2. (aT - y)/y: max =', mp.nstr(worst['aT_minus_y'], 4), '(need <= 0)')
print('3. 1 - max of |Im u(rho_e)| / H(y) =', mp.nstr(1 - worst['imu_over_H'], 4), '(need >= 0)')
print('5. M: max =', mp.nstr(worst['M'], 4), '(bound 0.95);  tau_bound + eps: max =',
      mp.nstr(worst['total'], 5), '(need < pi);  |Im u(rho_e)|: max =', mp.nstr(worst['imu'], 6))

# ---- 4a: y <= 1/10, exact. H <= taubar * P(zbar), taubar = (2/y)/(1 - y^2/2),
# zbar = y (1 + y^2 (1 - y^2/2)^2 / 8), P(z) = z - z^2/2 + z^3/3 >= log(1+z).  H < 2 <=> Q(y) < 0.
def mul(a, b):
    r = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, v in enumerate(b): r[i + j] += x * v
    return r
def add(*ps):
    r = [Fr(0)] * max(map(len, ps))
    for p in ps:
        for i, x in enumerate(p): r[i] += x
    return r
sc = lambda c, p: [c * x for x in p]
w = [Fr(1), Fr(0), Fr(-1, 2)]
zb = add([Fr(0), Fr(1)], sc(Fr(1, 8), mul([Fr(0)] * 3 + [Fr(1)], mul(w, w))))
z2 = mul(zb, zb); z3p = mul(z2, zb)
Q = add(zb, sc(Fr(-1, 2), z2), sc(Fr(1, 3), z3p), [Fr(0), Fr(-1), Fr(0), Fr(1, 2)])
assert Q[0] == 0 and Q[1] == 0 and Q[2] == Fr(-1, 2)
y0 = Fr(1, 10)
tailc = y0 * sum(abs(c) * y0 ** i for i, c in enumerate(Q[3:]))
print('4a. y <= 1/10: Q(y) = y^2 (-1/2 + y c(y)) with |y c(y)| <=', float(tailc), '< 1/2:', tailc < Fr(1, 2))

# ---- 4b: cells on [1/10, e^6], interval arithmetic
iv = mp.iv; iv.dps = 30
def tau_hi(y1):
    Y = iv.mpf(y1); return (2 * iv.atan2(Y, iv.mpf(1)) / iv.log(1 + Y * Y)).b
def h_hi(t, y2):
    t = iv.mpf(t); Y = iv.mpf(y2)
    return (t * iv.log(1 + Y * iv.sqrt(1 + 1 / (t * t)))).b
Y1 = mp.e ** 6
ratio = mp.mpf('1.004'); y = mp.mpf('0.1'); cells = 0; maxb = 0
while y < Y1:
    y2 = min(y * ratio, Y1 * (1 + mp.mpf('1e-20')))
    b = h_hi(tau_hi(y), y2); maxb = max(maxb, b); cells += 1
    assert b < 2, (y, b)
    y = y2
print('4b. 1/10 <= y <= e^6:', cells, 'cells, largest upper bound for H =', '%.6f' % float(maxb), '(need < 2)')

# ---- 4c: y >= e^6: H <= pi/2 + (pi/(2m)) log(1 + e^-m + 2m/pi), m = log y, decreasing for m >= 6
m = iv.mpf(6)
g = (iv.pi / (2 * m)) * iv.log(1 + iv.exp(-m) + 2 * m / iv.pi)
print('4c. y >= e^6: pi/2 + g(6) <=', '%.6f' % float((iv.pi / 2 + g).b), '(need < 2)')
