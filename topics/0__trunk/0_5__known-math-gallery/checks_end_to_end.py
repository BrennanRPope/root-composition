# End-to-end tests: known math run through the circle operation, a ∘ₖ b = a + b + k·ab.
# Each "fits" test feeds real textbook inputs through the operation at its k and compares with the textbook answer.
# Each "miss" test records a known mismatch (it passes while the mismatch is there) and then checks that the
# stated repair makes it fit. If a framework change ever fixes or breaks a miss, its line turns FAIL and shows up.
# Exact arithmetic (fractions) wherever the inputs allow; standard library only.
#
# Every entry is an independent function (no shared state, no order) and the entries run in parallel, each in its
# own process. Time limits (Brennan, Nov 30: "We need a time limit for each to run in"; "they should run in
# parallel"): an entry that runs past PER_ENTRY_SECONDS, or a suite past SUITE_SECONDS wall clock, fails.
PER_ENTRY_SECONDS = 1.0
SUITE_SECONDS = 10.0

from fractions import Fraction as F
import math, time, concurrent.futures as cf

def circ(a, b, k):            # the circle operation
    return a + b + k * a * b
def chain(xs, k):             # left to right
    r = xs[0]
    for x in xs[1:]: r = circ(r, x, k)
    return r

def entry_1():
    """1. Doppler and redshift stacking, k = 1 (1 + z multiplies) (field: physics and astronomy)"""
    results = []
    check = lambda name, cond: results.append((name, bool(cond)))
    check("fit 1a  redshifts 0.5 then 0.2 stack to 0.8, not 0.7", circ(F(1,2), F(1,5), 1) == F(4,5))
    c = 299792.458                                   # km/s
    z_cos = 0.0231                                   # a galaxy cluster's cosmological redshift (Coma, about 0.023)
    beta = 1000 / c                                  # one galaxy moving away inside it at 1000 km/s
    z_pec = math.sqrt((1 + beta) / (1 - beta)) - 1   # relativistic Doppler shift of that motion
    z_obs = (1 + z_cos) * (1 + z_pec) - 1            # textbook (e.g. Davis & Scrimgeour 2014)
    check("fit 1b  cluster redshift ∘₁ galaxy's own Doppler shift = observed redshift (to 1e-15)",
          abs(circ(z_cos, z_pec, 1) - z_obs) < 1e-15)
    check("fit 1c  plain adding misses by z₁z₂ (about 23 km/s here), the size peculiar-velocity work must keep",
          20 < (z_obs - z_cos - z_pec) * c < 26)
    # relativistic Doppler factors of collinear speeds multiply, so D − 1 composes by k = 1
    # uses: lift   (1 + z and the Doppler factors multiply, written inline; tools/law_coverage.py)
    D = lambda b: math.sqrt((1 + b) / (1 - b))
    u, v = 0.3, 0.5
    w = (u + v) / (1 + u * v)
    check("fit 1d  Doppler factors: (D(u)−1) ∘₁ (D(v)−1) = D(u⊕v)−1 for 0.3c and 0.5c", abs(circ(D(u)-1, D(v)-1, 1) - (D(w)-1)) < 1e-14)
    # the wall −1/k = −1: read in frequency, y = f_seen/f_sent − 1 also composes by k = 1, and y = −1 (zero
    # frequency, infinite redshift) is a horizon: no further shift brings the light back
    y = lambda z: 1 / (1 + z) - 1
    check("fit 1e  frequency shifts compose by k = 1 too", y(F(4,5)) == circ(y(F(1,2)), y(F(1,5)), 1))
    check("fit 1f  the wall: y = −1 (light from a horizon) stays −1 whatever shift follows", all(circ(F(-1), s, 1) == -1 for s in (F(-1,2), F(0), F(3))))
    return results

def entry_2():
    """2. Compound growth, k = 1 (field: finance and growth)"""
    results = []
    check = lambda name, cond: results.append((name, bool(cond)))
    check("fit 2a  +10% then +20% is +32%", circ(F(1,10), F(1,5), 1) == F(8,25))
    check("fit 2b  5% a year for three years is 15.7625%", chain([F(1,20)]*3, 1) == F(1261,8000))
    check("fit 2c  stacked discounts: 20% off then 10% off is 28% off", circ(F(-1,5), F(-1,10), 1) == F(-7,25))
    check("fit 2d  the wall: losing 100% can't be undone by any later gain", circ(F(-1), F(5), 1) == -1)
    check("fit 2e  in percentage points the dial is k = 1/100 and 10 ∘ 20 = 32: the same step as 0.1 ∘₁ 0.2 = 0.32, in other units",
          F(1, 100) * circ(F(10), F(20), F(1, 100)) == circ(F(1, 10), F(1, 5), 1) == F(8, 25))
    return results

def entry_3():
    """3. At least one of independent chances, k = −1 (field: probability)"""
    results = []
    check = lambda name, cond: results.append((name, bool(cond)))
    check("fit 3a  at least one six in two dice: 1/6 ∘₋₁ 1/6 = 11/36", circ(F(1,6), F(1,6), -1) == F(11,36))
    check("fit 3b  de Méré: at least one six in four rolls = 671/1296 (just over a half)", chain([F(1,6)]*4, -1) == F(671,1296) and F(671,1296) > F(1,2))
    check("fit 3c  the wall: a certain event absorbs, 1 ∘₋₁ p = 1", all(circ(F(1), p, -1) == 1 for p in (F(0), F(1,3), F(9,10))))
    return results

def entry_4():
    """4. Tsallis entropy of independent systems, k = 1 − q (Tsallis 1988) (field: information and statistical physics)"""
    results = []
    check = lambda name, cond: results.append((name, bool(cond)))
    def tsallis(ps, q): return (1 - sum(p**q for p in ps)) / (q - 1)
    A, B, q = [F(1,2), F(1,3), F(1,6)], [F(1,4), F(3,4)], 2
    AB = [a*b for a in A for b in B]
    check("fit 4a  S₂(A and B) = S₂(A) ∘₋₁ S₂(B) for two independent systems (exact)", tsallis(AB, q) == circ(tsallis(A, q), tsallis(B, q), 1 - q))
    check("fit 4b  q = 3: S₃(A and B) = S₃(A) ∘₋₂ S₃(B)", tsallis(AB, 3) == circ(tsallis(A, 3), tsallis(B, 3), -2))
    return results

def entry_5():
    """5. Relativistic velocity addition (speeds in units of c) (field: physics)"""
    results = []
    check = lambda name, cond: results.append((name, bool(cond)))
    vel = lambda a, b: (a + b) / (1 + a * b)
    h = F(1,2)
    check("miss 5a (expected)  no single k fits raw speeds: half c ⊕ half c is 4/5, while the k that fits that pair, −4/5, gets 0.3c ⊕ 0.5c wrong",
          vel(h, h) == F(4,5) and circ(h, h, F(-4,5)) == F(4,5) and circ(F(3,10), h, F(-4,5)) != vel(F(3,10), h))
    d = lambda s: (1 + s) / (1 - s) - 1               # Doppler factor squared, minus 1
    check("miss 5b  repair 1, change of variable: d(½) ∘₁ d(½) = 2 ∘₁ 2 = 8 = d(4/5)", circ(d(h), d(h), 1) == d(vel(h, h)) == 8)
    two_dial = lambda a, b, k, dd: (a + b + k*a*b) / (1 - dd*a*b)
    check("miss 5c  repair 2, the repo's second dial: k = 0, d = −1/c² is velocity addition exactly",
          all(two_dial(a, b, 0, -1) == vel(a, b) for a in (F(1,3), h, F(9,10)) for b in (F(1,5), F(2,3))))
    return results

def entry_6():
    """6. Lenses (powers P = 1/focal length, metres), thin-lens ray matrices as the textbook answer (field: optics)"""
    results = []
    check = lambda name, cond: results.append((name, bool(cond)))
    def system_power(Ps, gaps):
        M = [[F(1), F(0)], [F(0), F(1)]]
        for i, P in enumerate(Ps):
            M = [[M[0][0], M[0][1]], [M[1][0] - P*M[0][0], M[1][1] - P*M[0][1]]]
            if i < len(gaps):
                g = gaps[i]; M = [[M[0][0] + g*M[1][0], M[0][1] + g*M[1][1]], [M[1][0], M[1][1]]]
        return -M[1][0]
    P1, P2, P3, g = F(10), F(5), F(4), F(1,20)       # f = 10 cm, 20 cm, 25 cm; gaps 5 cm
    check("miss 6a  two lenses fit as is (Gullstrand): P = P₁ ∘₋g P₂, here f = 8 cm", circ(P1, P2, -g) == system_power([P1, P2], [g]) == F(25,2))
    check("miss 6b (expected)  three lenses 5 cm apart don't: the operation is off by exactly g·P₁P₃ (lens 1 and 3 sit 2g apart)",
          system_power([P1, P2, P3], [g, g]) - chain([P1, P2, P3], -g) == -g*P1*P3)
    g1, g2 = F(1,20), F(3,100)
    fixed = P1 + P2 + P3 - (g1*P1*P2 + g2*P2*P3 + (g1+g2)*P1*P3) + g1*g2*P1*P2*P3
    check("miss 6c  repair: weight each pair by its own distance (and the three-way corner by g₁g₂)", fixed == system_power([P1, P2, P3], [g1, g2]))
    return results

def entry_7():
    """7. Turns in 3D (unit quaternions), where order matters (field: geometry)"""
    results = []
    check = lambda name, cond: results.append((name, bool(cond)))
    def qmul(a, b):
        w1, x1, y1, z1 = a; w2, x2, y2, z2 = b
        return (w1*w2 - x1*x2 - y1*y2 - z1*z2, w1*x2 + x1*w2 + y1*z2 - z1*y2,
                w1*y2 - x1*z2 + y1*w2 + z1*x2, w1*z2 + x1*y2 - y1*x2 + z1*w2)
    s = math.sqrt(0.5)
    X, Y = (s, s, 0, 0), (s, 0, s, 0)                 # quarter turns about x and about y
    diff = max(abs(p - q) for p, q in zip(qmul(X, Y), qmul(Y, X)))
    check("miss 7a (expected)  x-then-y and y-then-x quarter turns differ, but numbers under the operation always commute",
          diff > 0.5 and circ(F(2,7), F(5,3), F(1,4)) == circ(F(5,3), F(2,7), F(1,4)))
    sub = lambda a, b: tuple(p - q for p, q in zip(a, b)); add = lambda a, b: tuple(p + q for p, q in zip(a, b))
    one = (1, 0, 0, 0)
    lawq = lambda a, b: add(add(a, b), qmul(a, b))    # a + b + ab on quaternions, k = 1
    check("miss 7b  repair: the same operation on quaternions (a = turn − 1) composes turns in order",
          max(abs(p - q) for p, q in zip(add(lawq(sub(X, one), sub(Y, one)), one), qmul(X, Y))) < 1e-15)
    return results

def entry_8():
    """8. Averaging (field: statistics)"""
    results = []
    check = lambda name, cond: results.append((name, bool(cond)))
    mean = lambda a, b: (a + b) / 2
    check("miss 8a (expected)  averaging isn't associative: (2,4) then 9 gives 6, 2 then (4,9) gives 17/4; the operation always is",
          mean(mean(F(2), F(4)), F(9)) == 6 and mean(F(2), mean(F(4), F(9))) == F(17,4)
          and circ(circ(F(2), F(4), F(1,3)), F(9), F(1,3)) == circ(F(2), circ(F(4), F(9), F(1,3)), F(1,3)))
    pair = lambda a, b: (a[0] + b[0], a[1] + b[1])    # carry (total, count), compose by plain adding (k = 0)
    lst = [(F(2), 1), (F(4), 1), (F(9), 1)]
    r1 = pair(pair(lst[0], lst[1]), lst[2]); r2 = pair(lst[0], pair(lst[1], lst[2]))
    check("miss 8b  repair: carry a count beside the total; either order gives the true mean 5", r1[0]/r1[1] == r2[0]/r2[1] == 5)
    return results

def entry_9():
    """9. Temperature scales as y = mx + b: Celsius to Fahrenheit is the operation at k = 1/40 (field: everyday measurement)"""
    results = []
    check = lambda name, cond: results.append((name, bool(cond)))
    # an element a is the line y = m·x + b with slope m = 1 + k·a and shift b = a
    as_line = lambda a, k: (1 + k * a, a)
    stack = lambda f, g: (f[0] * g[0], f[0] * g[1] + f[1])     # do g first, then f
    c_to_f = (F(9, 5), F(32))                                   # °F = 9/5 °C + 32 (textbook)
    k = (c_to_f[0] - 1) / c_to_f[1]                             # the dial: k = (m − 1)/b
    check("fit 9a  °F = 9/5 °C + 32 is the operation's element a = 32 at k = (m − 1)/b = 1/40", k == F(1, 40) and as_line(F(32), k) == c_to_f)
    check("fit 9b  its wall −1/k = −40 is the one temperature where both scales agree", -1 / k == -40
          and c_to_f[0] * F(-40) + c_to_f[1] == -40)
    back = -F(32) / (1 + k * 32)                                # the way back −a/(1 + k·a)
    check("fit 9c  the way back −a/(1 + k·a) = −160/9 is °C = 5/9 °F − 160/9, and there and back is a ∘ₖ a′ = 0",
          as_line(back, k) == (F(5, 9), F(-160, 9)) and circ(F(32), back, k) == 0)
    half = (F(7, 5), F(16))                                     # a 'half-way' scale: slope 1.4, shift 16, same k
    check("fit 9d  any scale that agrees with Celsius at −40 is on the same dial; slope 1.4, shift 16 stacked twice is 16 ∘ₖ 16 = 38.4",
          (half[0] - 1) / half[1] == k and stack(half, half) == as_line(circ(F(16), F(16), k), k))
    c_to_k = (F(1), F(27315, 100))                              # K = °C + 273.15: a translation, dial k = 0
    fk = stack(c_to_f, c_to_k); kf = stack(c_to_k, c_to_f)
    check("miss 9e (expected)  Kelvin then Fahrenheit is not Fahrenheit then Kelvin: the shifts differ by b₁b₂(k₁ − k₂)",
          fk != kf and fk[1] - kf[1] == c_to_f[1] * c_to_k[1] * (k - 0))
    apply = lambda f, x: f[0] * x + f[1]
    check("miss 9f  repair: keep the whole pair (m, b) and stack it as (m₁m₂, m₁b₂ + b₁); 100 °C read both ways comes out right",
          apply(fk, F(100)) == apply(c_to_f, apply(c_to_k, F(100))) and apply(kf, F(100)) == apply(c_to_k, apply(c_to_f, F(100)))
          and stack(half, half) == (F(49, 25), F(192, 5)))
    return results

def entry_10():
    """10. Fibonacci, and the sequence 2^F, written by the operation (field: number sequences)"""
    results = []
    check = lambda name, cond: results.append((name, bool(cond)))
    def written(k, steps=8):                    # the write rule: next = last ∘ₖ the entry before it
        log = [F(1), F(1)]
        for _ in range(steps):
            log.append(circ(log[-1], log[-2], k))
        return log
    fib = [1, 1, 2, 3, 5, 8, 13, 21, 34, 55]
    check("fit 10a  at k = 0 the write rule is Fibonacci's: 1, 1, 2, 3, 5, 8, ...", written(0) == fib)
    check("fit 10b  at k = 1 the lift 1 + L multiplies, a(n) = a(n−1)·a(n−2), so 1 + L is 2^F: 2, 2, 4, 8, 32, 256, ...",
          [1 + x for x in written(1)] == [2 ** f for f in fib])
    log = written(1)
    back = lambda a, k: -a / (1 + k * a)        # the way back
    old = [circ(back(log[t], 1), log[t + 1], 1) for t in range(1, len(log) - 1)]
    check("fit 10c  every write reads back: the entry before is the way back of last ∘ next, so the whole log runs backward exactly",
          old == log[:-2])
    return results

def entry_11():
    """11. Compounding more often closes on e, k = 1 (field: finance and growth)"""
    results = []
    check = lambda name, cond: results.append((name, bool(cond)))
    r = F(1, 20)                                 # 5% a year
    monthly = chain([r / 12] * 12, 1)            # twelve slices of r/12, composed by the operation at k = 1
    check("fit 11a  5% in twelve monthly slices, composed by the operation at k = 1, is the bank's (1 + r/12)^12 − 1, exactly",
          monthly == (1 + r / 12) ** 12 - 1)
    rf = float(r)
    sliced = lambda N, k=1.0: math.expm1(N * math.log1p(k * rf / N)) / k   # N slices at dial k, closed form
    gaps = [math.expm1(rf) - sliced(N) for N in (12, 365, 10 ** 6)]
    check("fit 11b  monthly, daily and a million slices fall short of continuous growth e^r − 1 by a gap that shrinks: "
          "1.09e-4, 3.60e-6, 1.31e-9", gaps[0] > gaps[1] > gaps[2] > 0 and abs(gaps[0] - 1.0920e-4) < 1e-7)
    lead = rf * rf * math.exp(rf) / 2
    check("fit 11c  the gap is about r²e^r/(2N): within 0.3% at monthly, 0.01% at daily, 1e-7 at a million",
          all(abs(g * N / lead - 1) < t for g, N, t in zip(gaps, (12, 365, 10 ** 6), (3e-3, 1e-4, 1e-7))))
    check("fit 11d  at any dial k the slices close on (e^(k·r) − 1)/k (here k = −1/2, a million slices, to 1e-9): "
          "e^r − 1 is the k = 1 member of the growth dial's family (page 1.2.5)",
          abs(sliced(10 ** 6, -0.5) - math.expm1(-0.5 * rf) / -0.5) < 1e-9)
    return results

ENTRIES = [entry_1, entry_2, entry_3, entry_4, entry_5, entry_6, entry_7, entry_8, entry_9, entry_10, entry_11]

def timed(fn):
    t = time.perf_counter(); res = fn(); return res, time.perf_counter() - t

if __name__ == "__main__":
    start = time.perf_counter(); ok = tot = 0
    with cf.ProcessPoolExecutor() as pool:
        futures = [pool.submit(timed, fn) for fn in ENTRIES]
        for fn, fut in zip(ENTRIES, futures):
            label = fn.__doc__.split(" (field")[0]
            try:
                res, secs = fut.result(timeout=SUITE_SECONDS)
            except cf.TimeoutError:
                res, secs = [], float("inf")
            for name, cond in res:
                tot += 1; ok += cond; print(("PASS " if cond else "FAIL ") + name)
            tot += 1; fast = secs <= PER_ENTRY_SECONDS; ok += fast
            print(("PASS " if fast else f"FAIL ({secs:.2f} s) ") + f"time  entry {label} finished within {PER_ENTRY_SECONDS:g} s")
    wall = time.perf_counter() - start
    tot += 1; ok += wall <= SUITE_SECONDS
    print(("PASS " if wall <= SUITE_SECONDS else f"FAIL ({wall:.2f} s) ") + f"time  whole suite finished within {SUITE_SECONDS:g} s wall clock")
    print(f"\n{ok}/{tot} checks pass")
