"""4.4.29.32.1 Deriving axioms 6 and 7: how far the core axioms go.

Brennan, Dec 3, 2026: "Let's work on deriving 7 and 7", then "Yes, 6 and 7". Floating-point companions to
lean-causal-composition/CausalComposition/Topics/Lean_4_4_29_32_1__ReadingsFromCore.lean, plus the pieces Lean can't hold here
(complex and quaternion values in floating point, a continuous clock).
D1  the operation's steps are the multiplications by slopes, on the real, complex and quaternion rungs, either side
D2  a clock made of one repeated step on the real rung: does any slope come home after n ticks other than 1 and -1?
D3  the same on the complex rung (one slope per n), and a continuous clock exp(t X): real X only stretches
D4  the split rung keeps the operation's laws, and its quarter turn (x, y) -> (-y, x) is no multiplication
D5  the quarter turn on the complex rung is a step but not a symmetry of the operation
D6  side by side, the dial drops out between two cells
D7  the meeting's curved part is no straight-line function of the side-by-side record, and is exact on the products
D8  what a record must keep: one meeting (rank 2), both meetings (rank 4 = the real tensor product), after sync (rank 2)
D10 the operation's order gap a∘b − b∘a is k·(ab − ba) on random 3×3 maps (where order matters)
D11 line maps of one dial commute; maps from dials k and j differ by the pure shift (k − j)·a·b
D12 two stretches in opposite orders differ by c·J (2D), and by a turn generator in 3D; a stretch then a stretch hides a turn
D13 a commutator's trace is 0 (never a nonzero multiple of 1), and a mirror turns J into −J
D9  the log view: in ln(slope) the meeting is a plain sum, so side by side is enough there (the exponential law)
"""
import json, numpy as np
out, res = [], {}
def say(s): print(s); out.append(s)
rng = np.random.default_rng(3212)
passes = 0
def ok(cond, label):
    global passes
    if not cond: raise SystemExit(f"FAIL {label}")
    passes += 1

def qmul(a, b):
    a0, a1, a2, a3 = a; b0, b1, b2, b3 = b
    return np.array([a0*b0 - a1*b1 - a2*b2 - a3*b3, a0*b1 + a1*b0 + a2*b3 - a3*b2,
                     a0*b2 - a1*b3 + a2*b0 + a3*b1, a0*b3 + a1*b2 - a2*b1 + a3*b0])
rungs = {'real': (lambda a, b: a*b, lambda: rng.normal(), 1.0),
         'complex': (lambda a, b: a*b, lambda: complex(*rng.normal(size=2)), 1.0),
         'quaternion': (qmul, lambda: rng.normal(size=4), np.array([1., 0, 0, 0]))}

# ---------- D1 ----------
D1 = {}
for name, (mul, draw, one) in rungs.items():
    worst = 0.0
    for _ in range(300):
        a, m = draw(), draw(); k = rng.normal() + 0.1
        b = (m - one) / k                      # the value whose slope is m
        right = one + k*(a + b + k*mul(a, b)); left = one + k*(b + a + k*mul(b, a))
        worst = max(worst, np.max(abs(right - mul(one + k*a, m))), np.max(abs(left - mul(m, one + k*a))))
    D1[name] = float(worst); ok(worst < 1e-9, 'D1')
    say(f"D1 {name:10s}: compose with b = (m - 1)/k, on the right or the left, vs multiply the slope by m: largest gap {worst:.1e}")
say("   the operation's own steps are exactly the multiplications by slopes (where order matters, both kinds)")
res['D1'] = D1

# ---------- D2 ----------
D2 = {}
for n in range(1, 13):
    roots = np.roots([1] + [0]*(n - 1) + [-1])
    real = sorted(set(round(float(r.real), 9) for r in roots if abs(r.imag) < 1e-9))
    D2[n] = real; ok(set(real) <= {1.0, -1.0}, 'D2')
say("D2 real rung: slopes u with u^n = 1 for n = 1..12 that are real: " + "; ".join(f"n={n}: {D2[n]}" for n in (2, 3, 4, 6, 12)))
say("   on a line a repeated step only stands still (u = 1) or flips (u = -1, across the wall -1/k): no clock of 3 or more ticks")
res['D2'] = {str(n): v for n, v in D2.items()}

# ---------- D3 ----------
D3 = {}
for n in (3, 4, 6, 12):
    u = np.exp(2j*np.pi/n); states = [u**t for t in range(n + 1)]
    D3[n] = float(abs(states[-1] - 1)); ok(D3[n] < 1e-12 and len(set(np.round(states[:-1], 9))) == n, 'D3')
say("D3 complex rung: u = exp(2 pi i/n) comes home after exactly n ticks for n = 3, 4, 6, 12 (largest miss %.0e); u = i is the quarter turn" % max(D3.values()))
ts = np.linspace(0, 30, 3001); real_clock = np.exp(0.3*ts); cx_clock = np.exp(1j*0.3*ts)
back_real = float(np.min(abs(real_clock[ts > 5] - 1))); back_cx = float(np.min(abs(cx_clock[ts > 5] - 1)))
ok(back_real > 1 and back_cx < 0.02, 'D3c')
say(f"   continuous clock exp(t X): real X = 0.3 never comes back after t = 5 (closest {back_real:.2f}); X = 0.3 i comes back (closest {back_cx:.3f} on the grid)")
res['D3'] = dict(discrete={str(n): v for n, v in D3.items()}, real_return=back_real, complex_return=back_cx)

# ---------- D4 ----------
def smul(a, b): return a*b                     # split pairs: place by place
worst = 0.0
for _ in range(300):
    a, b, c = rng.normal(size=(3, 2)); k = rng.normal()
    o = lambda x, y: x + y + k*smul(x, y)
    worst = max(worst, np.max(abs(o(o(a, b), c) - o(a, o(b, c)))), np.max(abs(o(a, b) - o(b, a))))
ok(worst < 1e-12, 'D4a')
J = np.array([[0., -1], [1, 0]])
# best split multiplier diag(p, q) fitted to J: residual
X = rng.normal(size=(2, 200)); Y = J @ X
p = np.dot(X[0], Y[0])/np.dot(X[0], X[0]); q = np.dot(X[1], Y[1])/np.dot(X[1], X[1])
resid = float(np.linalg.norm(Y - np.diag([p, q]) @ X)/np.linalg.norm(Y)); ok(resid > 0.9, 'D4b')
say(f"D4 split rung: grouping and order-freeness hold to {worst:.0e}; J = (x, y) -> (-y, x) has J^2 = -1, but the best split")
say(f"   multiplier misses it by {resid:.2f} of its size: the operation's laws can't tell a step from a turn laid on top")
res['D4'] = dict(laws=worst, relative_miss=resid)

# ---------- D5 ----------
gap = 0.0; stepgap = 0.0
for _ in range(300):
    a, b = complex(*rng.normal(size=2)), complex(*rng.normal(size=2)); k = rng.normal() + 0.1
    o = lambda x, y: x + y + k*x*y
    gap = max(gap, abs(1j*o(a, b) - o(1j*a, 1j*b)))
    stepgap = max(stepgap, abs((1 + k*o(a, (1j - 1)/k)) - 1j*(1 + k*a)))
ok(gap > 0.1 and stepgap < 1e-9, 'D5')
say(f"D5 complex rung: composing with (i - 1)/k turns every slope by i (gap {stepgap:.0e}), while i(a∘b) vs (ia)∘(ib) differ by up to {gap:.1f}:")
say("   a turn moves a value along the operation; it isn't a symmetry of it")
res['D5'] = dict(step_gap=stepgap, symmetry_gap=gap)

# ---------- D6 ----------
worst = 0.0
for _ in range(300):
    a, b, k = rng.normal(size=3)*3
    A = np.array([a, 0.]); B = np.array([0., b])
    worst = max(worst, np.max(abs(A + B + k*A*B - (A + B))))
ok(worst == 0.0, 'D6')
say("D6 side by side: (a, 0) ∘ (0, b) = (a, b) for every dial k (largest gap %.0e): the cells can't meet through k·ab" % worst)
res['D6'] = worst

# ---------- D7 ----------
N = 400
x = rng.normal(size=(N, 2)); y = rng.normal(size=(N, 2))
re_meet = x[:, 0]*y[:, 0] - x[:, 1]*y[:, 1]
side = np.column_stack([np.ones(N), x, y])
prods = np.column_stack([x[:, i]*y[:, j] for i in range(2) for j in range(2)])
r_side = float(np.linalg.norm(side @ np.linalg.lstsq(side, re_meet, rcond=None)[0] - re_meet)/np.linalg.norm(re_meet))
r_prod = float(np.linalg.norm(prods @ np.linalg.lstsq(prods, re_meet, rcond=None)[0] - re_meet)/np.linalg.norm(re_meet))
ok(r_side > 0.9 and r_prod < 1e-12, 'D7')
say(f"D7 Re(x·y) fitted by a straight line in (1, x1, x2, y1, y2): misses {r_side:.2f} of it; by the four products xi·yj: misses {r_prod:.0e}")
res['D7'] = dict(side_by_side_miss=r_side, products_miss=r_prod)

# ---------- D8 ----------
# coordinates of the four products (p11, p12, p21, p22) -> meetings
M_xy = np.array([[1, 0, 0, -1], [0, 1, 1, 0]])          # Re, Im of x·y
M_xyb = np.array([[1, 0, 0, 1], [0, -1, 1, 0]])          # Re, Im of x·conj(y)
r1 = int(np.linalg.matrix_rank(M_xy)); r2 = int(np.linalg.matrix_rank(np.vstack([M_xy, M_xyb])))
ok(r1 == 2 and r2 == 4, 'D8')
# after sync: B's turning direction agreed, records that differ only by x·conj(y) are one -> C ⊗_C C has real dim 2
say(f"D8 the meeting x·y alone reads rank {r1} of the 4 products; with x·ȳ (B's clock turned the other way) rank {r2}:")
say("   unsynced clocks need the full 4 = C ⊗_R C (axiom 7's real tensor product); once sync agrees the turning direction,")
say("   x·y alone is the record, rank 2 = C ⊗_C C, the complex pair 4.4.29.32 W3 lands on")
res['D8'] = dict(one_meeting_rank=r1, both_meetings_rank=r2)

# ---------- D9 ----------
worst = 0.0
for _ in range(300):
    a, b = rng.normal(size=2)*0.5; k = abs(rng.normal()) + 0.1
    ln = lambda v: np.log(1 + k*v)
    worst = max(worst, abs(ln(a + b + k*a*b) - (ln(a) + ln(b))))
ok(worst < 1e-12, 'D9')
say(f"D9 log view: ln(1 + k(a∘b)) = ln(1 + ka) + ln(1 + kb) (gap {worst:.0e}): in logs the meeting is a plain sum, so side by")
say("   side is enough there. Which way records add (logs or slopes) decides between the direct sum and the product.")
res['D9'] = worst

# ---------- D10 ----------
worst = 0.0
for _ in range(200):
    a, b = rng.normal(size=(2, 3, 3)); k = rng.normal()
    circ = lambda x, y: x + y + k*(x @ y)
    worst = max(worst, np.abs((circ(a, b) - circ(b, a)) - k*(a @ b - b @ a)).max())
ok(worst < 1e-12, 'D10')
say(f"D10 order gap on random 3×3 maps: a∘b − b∘a = k·(ab − ba) (gap {worst:.0e}). The operation adds nothing to the")
say("   commutator but the dial: order matters for the operation exactly where it matters for the values")
res['D10'] = worst

# ---------- D11 ----------
lm = lambda k, a, x: (1 + k*a)*x + a
w_same = 0.0; w_cross = 0.0
for _ in range(300):
    k, j, a, b = rng.normal(size=4); xs = rng.normal(size=5)
    w_same = max(w_same, np.abs(lm(k, a, lm(k, b, xs)) - lm(k, b, lm(k, a, xs))).max())
    w_cross = max(w_cross, np.abs(lm(k, a, lm(j, b, xs)) - lm(j, b, lm(k, a, xs)) - (k - j)*a*b).max())
ok(w_same < 1e-12 and w_cross < 1e-12, 'D11')
say(f"D11 line maps x -> (1 + k·a)x + a: one dial commutes (gap {w_same:.0e}, all fix -1/k); dials k and j differ in order")
say(f"   by the same shift (k - j)·a·b at every x (gap {w_cross:.0e}). A shift has slope 1: on a line, order never turns")
res['D11'] = dict(same=w_same, cross=w_cross)

# ---------- D12 ----------
J = np.array([[0., -1.], [1., 0.]])
w2 = 0.0; w3 = 0.0
for _ in range(300):
    A, B = rng.normal(size=(2, 2, 2)); A = A + A.T; B = B + B.T
    C = A @ B - B @ A
    c = C[1, 0]
    w2 = max(w2, np.abs(C - c*J).max())
    A3, B3 = rng.normal(size=(2, 3, 3)); A3 = A3 + A3.T; B3 = B3 + B3.T
    C3 = A3 @ B3 - B3 @ A3
    w3 = max(w3, np.abs(C3 + C3.T).max())
def stretch(s, ang):
    c_, s_ = np.cos(ang), np.sin(ang); R = np.array([[c_, -s_], [s_, c_]])
    return R @ np.diag([s, 1/s]) @ R.T
S1, S2 = stretch(2.0, 0.0), stretch(2.0, np.pi/4)
P = S2 @ S1
U, sv, Vt = np.linalg.svd(P); Rp = U @ Vt                       # polar part: the turn hidden in two stretches
theta = float(np.degrees(np.arctan2(Rp[1, 0], Rp[0, 0])))
Pr = S1 @ S2; U2, _, Vt2 = np.linalg.svd(Pr); theta_r = float(np.degrees(np.arctan2((U2 @ Vt2)[1, 0], (U2 @ Vt2)[0, 0])))
ok(w2 < 1e-12 and w3 < 1e-12 and abs(theta) > 1 and abs(theta + theta_r) < 1e-9, 'D12')
say(f"D12 two stretches (symmetric maps) in opposite orders differ by c·J in 2D (gap {w2:.0e}) and by an antisymmetric")
say(f"   map, a turn generator, in 3D (gap {w3:.0e}). Stretch ×2 along 0° then along 45°: the result hides a turn of")
say(f"   {theta:.2f}°, and the other order turns {theta_r:.2f}°. Same picture as two boosts in different directions")
say("   (the Thomas-Wigner turn); known as [p, p] ⊂ k in a Cartan decomposition")
res['D12'] = dict(gap2=w2, gap3=w3, turn_deg=theta, turn_other_order_deg=theta_r)

# ---------- D13 ----------
wt = 0.0
for n in (2, 3, 5, 8):
    A, B = rng.normal(size=(2, n, n))
    wt = max(wt, abs(np.trace(A @ B - B @ A)))
Mr = np.diag([1., -1.])
flip = np.abs(Mr @ J @ Mr + J).max()
ok(wt < 1e-12 and flip == 0, 'D13')
say(f"D13 trace of ab - ba is 0 for n = 2, 3, 5, 8 (worst {wt:.0e}), so ab - ba = c·1 forces c = 0: [x, p] = iħ·1 needs")
say("   infinitely many dimensions (Wintner 1947, Wielandt 1949). A mirror turns J into -J: which way the gap turns")
say("   belongs to a frame")
res['D13'] = dict(trace=wt, mirror_gap=float(flip))

say(f"all {passes} checks pass")
json.dump(res, open('results.json', 'w'), indent=1)
open('checks_output.txt', 'w').write('\n'.join(out) + '\n')
