"""Page 9.2.5.9.1.7: a curve that never stops is never read as rest.
Run through tools/run_checks.py. Exact fractions where a line says exact; the rest is floating point."""
from fractions import Fraction as Fr
from itertools import product
from math import exp, log, cos, sin, pi, sqrt
import random
from needle import needle, bend, loop, out_and_back, corner, there_and_back, by_clock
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

# 6. Same layer aggregates, same curve: the steps of the Lean proof, on examples
dot = lambda p, q: sum(a*b for a, b in zip(p, q))
def carry(steps, w):
    y, Z = Fr(1), (Fr(0), Fr(0))
    for v in steps: y, Z = y + w*dot(v, Z), (Z[0] + y*v[0], Z[1] + y*v[1])
    return y, Z
some = lambda n, d=9: [(Fr(random.randint(-d, d), 7), Fr(random.randint(-d, d), 7)) for _ in range(n)]
good = True
for _ in range(300):
    a, b, w = some(5), some(4), Fr(random.randint(-9, 9), 4)
    x, y = carry(a, w), carry(b, w); back = a + [(-p, -q) for p, q in reversed(b)]
    good &= carry(back, w)[0] == x[0]*y[0] - w*dot(x[1], y[1])
check("exact: the reading of there and back is the pairing of the two readings, at strengths of either sign", good)
good = True
for _ in range(300):
    v = some(6); tot = tuple(sum(c) for c in zip(*v))
    first = (carry(v, Fr(1, 10**9))[0] - 1)*10**9
    good &= abs(2*first - (dot(tot, tot) - sum(dot(p, p) for p in v))) < Fr(1, 10**4)
check("the first layer is half the square of how far a walk got, less half the squares of its steps", good)
good = True
for _ in range(2000):
    A, B, C = (tuple(random.uniform(-1, 1) for _ in range(2)) for _ in range(3))
    if max(dot(A, A), dot(B, B), dot(C, C)) >= 1: continue
    good &= 1 - dot(A, B) <= 2*((1 - dot(A, C)) + (1 - dot(B, C))) + 1e-12
check("four points: two needles that both pair small with a third pair small with each other", good)
def weights(n):
    c = [1] + [0]*(n + 2)
    for _ in range(n): c = [2*c[0] + 2*c[1]] + [c[k-1] + 2*c[k] + c[k+1] for k in range(1, n + 2)] + [0]
    return c
good = True
for n in (1, 2, 5, 12):
    c = weights(n); q = [Fr(random.randint(-9, 9), 5) for _ in range(2*n)]; p = lambda x: sum(a*x**i for i, a in enumerate(q))
    good &= c[0]*p(0) == -sum((-1)**k*c[k]*(p(Fr(k, 3)) + p(Fr(-k, 3))) for k in range(1, n + 1)) and max(c) == c[0]
check("exact: a polynomial with 2n coefficients is settled at 0 by the n places on either side, with shares at most 1", good)
one, two = by_clock(bend, 3.0, lambda x: 3*x), by_clock(bend, 3.0, lambda x: 3*x*(1 + x)/2)
other = by_clock(lambda t: tuple(-c if k else c for k, c in enumerate(bend(t))), 3.0, lambda x: 3*x)
same = [there_and_back(one, two, w) for w in (-9, -4, -1, 1, 4, 9)]; far = [there_and_back(one, other, w) for w in (-9, -4, -1, 1, 4, 9)]
check("there and back along one curve by two clocks reads as rest at every strength", all(abs(x - 1) < 1e-2 for x in same), "largest gap %.1e" % max(abs(x - 1) for x in same))
check("there and back along two different curves grows with the strength, and stays within 1 below 0", far[-1] > 100 and all(abs(x) <= 1 + 1e-9 for x in far[:3]), ", ".join(f"{x:.3g}" for x in far))
print(f"ok ({ok} pass)")
