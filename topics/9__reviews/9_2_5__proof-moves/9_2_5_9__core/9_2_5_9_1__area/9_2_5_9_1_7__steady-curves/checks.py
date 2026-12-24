"""Page 9.2.5.9.1.7: a curve that never stops is never read as rest.
Run through tools/run_checks.py. Exact fractions where a line says exact; the rest is floating point."""
from fractions import Fraction as Fr
from itertools import product
from math import exp, log, cos, sin, pi, sqrt
import random
from needle import needle, bend, loop, out_and_back, corner
random.seed(7)
ok = 0
def check(name, cond, note=""):
    global ok
    print(("PASS " if cond else "FAIL ") + name + (": " + note if note else "")); assert cond; ok += 1

# --- series of words, cut off at N letters, exact -----------------------------------------------------------------
def mul(p, q, N):
    r = {}
    for a, x in p.items():
        for b, y in q.items():
            if len(a) + len(b) <= N: r[a+b] = r.get(a+b, 0) + x*y
    return {w: c for w, c in r.items() if c}
def letter(v): return {(i,): Fr(c) for i, c in enumerate(v) if c}
def add(p, q, s=1):
    r = dict(p)
    for w, c in q.items(): r[w] = r.get(w, 0) + s*c
    return {w: c for w, c in r.items() if c}
ONE = {(): Fr(1)}
def strides(v, n, N, undo=False):      # n strides of v/n, taken; undone if asked
    h = [Fr(c)/n for c in v]
    if not undo: f = add(ONE, letter(h))
    else:
        f, t = dict(ONE), dict(ONE); m = letter([-c for c in h])
        for _ in range(N): t = mul(t, m, N); f = add(f, t)
    r = dict(ONE)
    for _ in range(n): r = mul(r, f, N)
    return r
def smooth(v, N, undo=False):          # a straight piece of a curve: e^v
    r, t = dict(ONE), dict(ONE); m = letter([-c for c in v] if undo else v)
    for k in range(1, N+1): t = {w: c/k for w, c in mul(t, m, N).items()}; r = add(r, t)
    return r
cross = lambda p, q: p[0]*q[1] - p[1]*q[0]
sub = lambda p, q: (p[0]-q[0], p[1]-q[1])

# 1. The swap: first difference is the triangle of the tips
pts = list(product(range(-2, 3), repeat=2))
good = True
for _ in range(400):
    a, b, c = (random.choice(pts) for _ in range(3))
    for f in (lambda v, u=False: strides(v, 1, 2, u), lambda v, u=False: strides(v, 2, 2, u), lambda v, u=False: smooth(v, 2, u)):
        l = mul(mul(f(a), f(b, True), 2), f(c), 2); r = mul(mul(f(c), f(b, True), 2), f(a), 2)
        good &= add(l, r, -1).get((0, 1), 0) == cross(sub(a, b), sub(c, b))
check("exact: swapping a and c round an undone b changes the face by twice the triangle of the tips, whatever the strides", good)

# 2. How many strides the swap survives
def swaps(n):
    ex = []
    N = 4
    f = {v: (strides(v, n, N) if n else smooth(v, N), strides(v, n, N, True) if n else smooth(v, N, True)) for v in pts}
    for a, b, c in product(pts, repeat=3):
        if a == b or b == c or a >= c: continue
        if cross(sub(a, b), sub(c, b)) != 0: continue       # by check 1
        if cross(a, b) == 0 == cross(b, c) == cross(a, c): continue   # one line through the start: always
        l = mul(mul(f[a][0], f[b][1], N), f[c][0], N); r = mul(mul(f[c][0], f[b][1], N), f[a][0], N)
        ex.append(l == r)
    return sum(ex), len(ex)
for n in (1, 2, 3, 0):
    s, t = swaps(n)
    check(f"exact: tips on one line off the start, {n or 'endlessly many'} stride(s)", s == (t if n == 1 else 0), f"{s} of {t} swaps keep the layer aggregates")

kap = 1.5
T = 4.0
for lam in (3, 10, 40):
    o = needle(bend, T, lam); n = len(o)-1; bad = 0
    for i, (z, L) in enumerate(o):
        t = i*T/n; a = bend(t); e = 1-(a[0]*z[0]+a[1]*z[1]); bad = max(bad, e-(kap/lam+exp(-lam*t)))
    check(f"lag of the needle within turning/strength + start-up, strength {lam}", bad < 1e-6, f"length read as {o[-1][1]/lam:.4f}, true {T}, floor {T-(kap*T+1)/lam:.4f}")

# 3. The clock: x(t).y(t) follows e^(s(T-t)); the exact error identity is used in the page's proof
def clock(u, lam, s, n=8000):
    y = needle(u, T, lam, n); x = needle(u, T, lam+s, n, back=True); top = y[-1][1]; worst = 0
    I = [0.0, 0.0]
    for i in range(n+1):
        t = i*T/n; (zy, Ly), (zx, Lx) = y[i], x[n-i]
        w = exp(Ly+Lx-top)*(1+zx[0]*zy[0]+zx[1]*zy[1]); 
        worst = max(worst, abs(w/exp(s*(T-t))-1)); a = u(t); c = (0.5 if i in (0, n) else 1)*T/n
        I[0] += c*w*a[0]; I[1] += c*w*a[1]
    return worst, I
rows = [(lam, clock(bend, lam, 0.7)[0]) for lam in (10, 20, 40, 80)]
check("the clock's error falls at least like one over the strength", all(rows[i][1]/rows[i+1][1] > 2 for i in range(3)), ", ".join(f"{l}: {w:.4f}" for l, w in rows))

# 4. Corners: any turn short of straight back is caught up with
for deg in (90, 150, 175):
    th = deg*pi/180
    L = needle(corner(deg), 2.0, 40, 40000)[-1][1]; want = 80 + log((1+cos(th))/2) - log(2)
    check(f"corner of {deg} degrees costs only the factor (1 + cos)/2", abs(L-want) < 1e-2, f"log of the reading {L:.3f}, predicted {want:.3f}")
L = needle(out_and_back, 4.0, 5, 40000)[-1][1]
check("walked and walked back: the reading returns to the start", abs(L) < 1e-6, f"log of the reading {L:.1e}")
L = needle(loop, 1.0, 40, 40000)[-1][1]
check("a loop is not walked back: it ends where it started and still reads its length", 35 < L < 40, f"log of the reading {L:.2f}, strength times length 40")

# 5. The chain version, exact fractions: gentle turning chains never read as rest, with a gap that doesn't shrink with the stride
def rat(t): t = Fr(t); return ((1-t*t)/(1+t*t), 2*t/(1+t*t))
def chain(N, T, slope, lam):
    d = Fr(T)/N; h = lam*d; y0, Y = Fr(1), (Fr(0), Fr(0)); q = []
    us = [rat(slope*Fr(i, N)) for i in range(N)]; kd = 0
    for i, w in enumerate(us):
        if i: kd = max(kd, float(sum((a-b)**2 for a, b in zip(w, us[i-1])))**.5)
        p = w[0]*Y[0]+w[1]*Y[1]; q.append(p); y0, Y = y0+h*p, (Y[0]+h*y0*w[0], Y[1]+h*y0*w[1])
        y0, Y = Fr(round(y0*10**15), 10**15), tuple(Fr(round(c*10**15), 10**15) for c in Y)
    return float(y0), min(q), kd/float(d)
for N in (40, 160, 640):
    y, m, k = chain(N, 2, Fr(2), Fr(8)); check(f"chain of {N} steps", m >= 0 and y > 1+8*(8-2*k)*4/2*0.5, f"reading {y:.4g}, turning {k:.3f}")
print(f"ok ({ok} pass)")
