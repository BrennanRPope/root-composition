# Can the dial be written by the log, so the geometry moves with the dynamics?
# Exact arithmetic (fractions, integers mod a prime) throughout.
# Element a on dial k is the map y = m x + b with slope m = 1 + k*a and intercept b = a (0.7). Every map with b != 0
# lies on exactly one dial, k = (m - 1)/b; the shifts (m = 1) are dial 0. Here a whole map is written as (m, b).
import json, random
from fractions import Fraction as F

random.seed(20261201)
R = {}
def chk(name, ok, info):
    R[name.split()[0]] = {"pass": bool(ok), "check": name, "info": info}
    print(("PASS " if ok else "FAIL ") + name + "  " + info)

P = 1000003
def ip(x): return pow(x % P, P - 2, P)
# maps as (m, b); comp(f, g) is "do g, then f": x -> f(g(x))
def comp(f, g):  return (f[0] * g[0], f[0] * g[1] + f[1])
def undo(f):     return (1 / f[0], -f[1] / f[0])
def compp(f, g): return (f[0] * g[0] % P, (f[0] * g[1] + f[1]) % P)
def undop(f):    i = ip(f[0]); return (i, (-f[1]) * i % P)
def dialp(f):    return None if f[1] % P == 0 else (f[0] - 1) * ip(f[1]) % P
def rq(): return F(random.randint(-90, 90), random.randint(20, 100))
def elem(a, k): return (1 + k * a, a)                      # element a on dial k as a map

# the self-writing log on whole maps. "sandwich": L_i(t+1) = L_{i-1}(t) o undo(L_i(t-1)) o L_{i+1}(t);
# "onesided": L_i(t+1) = L_{i-1}(t) o L_{i+1}(t) o undo(L_i(t-1)); "mass": sandwich then one more power of L_i(t).
def write(prev, cur, rule="sandwich"):
    n = len(cur); out = []
    for i in range(n):
        Lf, Rt, O = cur[i - 1], cur[(i + 1) % n], undop(prev[i])
        if rule == "sandwich": w = compp(compp(Lf, O), Rt)
        elif rule == "onesided": w = compp(compp(Lf, Rt), O)
        else: w = compp(compp(compp(Lf, O), Rt), cur[i])
        out.append(w)
    return out
def run(r0, r1, T, rule="sandwich"):
    rows = [r0, r1]
    for _ in range(T): rows.append(write(rows[-2], rows[-1], rule))
    return rows
def rmap(): return (random.randint(1, P - 1), random.randint(0, P - 1))

# ---------------------------------------------------------------- D1: the dial of a composite is a weighted mean
# Do f (dial k1, value a1), then g (dial k2, value a2). The composite has slope m1 m2 and intercept m2 a1 + a2, so its
# dial is (m1 m2 - 1)/(m2 a1 + a2) = (k1 * m2 a1 + k2 * a2)/(m2 a1 + a2): the two dials averaged, weighted by what each
# value contributes to the composite's intercept. Equal dials give that dial back (the plain law: dials never move).
ok = True; same = True; outside = 0
for _ in range(3000):
    k1, k2, a1, a2 = rq(), rq(), rq(), rq()
    f, g = elem(a1, k1), elem(a2, k2)
    if f[0] == 0 or g[0] == 0: continue
    c = comp(g, f); w1, w2 = g[0] * a1, a2
    if c[1] == 0: continue
    k3 = (c[0] - 1) / c[1]
    ok &= k3 == (k1 * w1 + k2 * w2) / (w1 + w2)
    outside += not (min(k1, k2) <= k3 <= max(k1, k2))
    same &= comp(elem(a2, k1), f) == elem(a1 + a2 + k1 * a1 * a2, k1)
chk("D1 dial-mean", ok and same, f"3000 random pairs (exact fractions): the composite's dial is (k1 w1 + k2 w2)/(w1 + w2) with "
    f"w1 = m2 a1, w2 = a2, the intercept contributions; equal dials stay put (the plain law). {outside} of the composites "
    "fall outside [k1, k2], where a weight is negative: a mean, but not always a convex one")

# ---------------------------------------------------------------- D2: what a dial update is allowed to look like
# Changing the unit of value (a -> s a, k -> k/s) is a symmetry of the law: the lift 1 + k a and every composition are
# unchanged. A rule for the next dial must respect it, so it can only be k times a function of lifts. The
# first guess, "compose k with the entry under the law" (k -> k o_k a = k + a + k^2 a), adds a dial to a value and breaks
# it: the same log written in two units gives different lifts. The composite-dial rule of D1 respects it.
def lifts_kcomp(a_seq, k, s):
    out = []
    for a in a_seq:
        a = s * a; out.append(1 + k * a); k = k + a + k * k * a
    return out
def lifts_cov(a_seq, k, s):                                   # k -> k * m (dial times the lift just written)
    out = []
    for a in a_seq:
        a = s * a; m = 1 + k * a; out.append(m); k = k * m
    return out
seq = [rq() for _ in range(8)]; k0 = F(3, 7); s = F(5, 2)
bad = lifts_kcomp(seq, k0, 1) != lifts_kcomp(seq, k0 / s, s)
good = lifts_cov(seq, k0, 1) == lifts_cov(seq, k0 / s, s)
okc = True
for _ in range(200):
    k1, k2, a1, a2 = rq(), rq(), rq(), rq(); c = comp(elem(a2, k2), elem(a1, k1)); cs = comp(elem(s * a2, k2 / s), elem(s * a1, k1 / s))
    if c[1] != 0: okc &= (cs[0] - 1) / cs[1] == ((c[0] - 1) / c[1]) / s
chk("D2 unit-test", bad and good and okc, "a -> s a, k -> k/s keeps every lift; the update k -> k o_k a gives different lifts in "
    "two units (a miss: it adds a dial to a value), k -> k m keeps them, and the composite dial of D1 scales as 1/s on 200 "
    "pairs: only updates of the form k times a function of lifts are allowed")

# ---------------------------------------------------------------- D3: a miss, writes on the record's own dial
# The most direct "dial written by the log": take each new entry on the dial of everything written so far. Maps on one
# dial share their wall and commute, so the record never leaves its first dial: the geometry freezes.
ok = True
for _ in range(20):
    k = rq(); rec = elem(rq(), k)
    for _ in range(40):
        kr = (rec[0] - 1) / rec[1]; ok &= kr == k
        rec = comp(elem(rq(), kr), rec)
chk("D3 frozen-dial", ok, "20 records of 40 writes each, every write taken on the record's own dial (exact): the record's "
    "dial never changes. A dial the log adopts can't move; it moves only when entries come from different dials")

# ---------------------------------------------------------------- D4: the self-writing log on whole maps reads back
# Write the 4.4.20 log on whole maps, each cell's entry carrying its own dial. Every write is undone exactly:
# L_i(t-1) = L_{i+1}(t) o undo(L_i(t+1)) o L_{i-1}(t). 61 cells, 150 rows, mod p; keep only the last two rows and read
# back to the first two.
n, T = 61, 150
r0 = [rmap() for _ in range(n)]; r1 = [rmap() for _ in range(n)]
rows = run(r0, r1, T)
a, b = rows[-1], rows[-2]
for _ in range(T):
    prev = [compp(compp(b[(i + 1) % n], undop(a[i])), b[i - 1]) for i in range(n)]
    a, b = b, prev
okback = (b, a) == (r0, r1)
moved = sum(dialp(rows[-1][i]) != dialp(rows[-2][i]) for i in range(n))
chk("D4 reads-back", okback and moved > n // 2, f"61 cells, 150 rows mod p: from the last two rows the first two come back "
    f"exactly; the dial of {moved} of 61 cells changed on the last write alone (the geometry moves, nothing is lost)")

# ---------------------------------------------------------------- D5: the catch, the climb runs by itself
# Slopes multiply under any composition, so the slope field of the whole-map log obeys the 4.4.20 lift log exactly,
# whatever the intercepts. Same slopes, two different intercept seeds: identical slopes at every row, different dials.
# True for every write rule that is a word in the maps (here three: sandwich, one-sided, with a mass term).
okall = True; differ = True
for rule in ("sandwich", "onesided", "mass"):
    m0 = [random.randint(1, P - 1) for _ in range(n)]; m1 = [random.randint(1, P - 1) for _ in range(n)]
    A = run([(m, random.randint(0, P - 1)) for m in m0], [(m, random.randint(0, P - 1)) for m in m1], 80, rule)
    B = run([(m, random.randint(0, P - 1)) for m in m0], [(m, random.randint(0, P - 1)) for m in m1], 80, rule)
    lifts = [m0, m1]
    for _ in range(80):
        p_, c_ = lifts[-2], lifts[-1]
        nxt = [c_[i - 1] * c_[(i + 1) % n] * ip(p_[i]) % P for i in range(n)]
        if rule == "mass": nxt = [x * c_[i] % P for i, x in enumerate(nxt)]
        lifts.append(nxt)
    okall &= all([f[0] for f in A[t]] == lifts[t] == [f[0] for f in B[t]] for t in range(len(A)))
    differ &= [dialp(f) for f in A[-1]] != [dialp(f) for f in B[-1]]
chk("D5 climb-runs-alone", okall and differ, "three write rules (sandwich, one-sided, with a mass term), 80 rows mod p: the "
    "slopes are exactly the 4.4.20 lift log and identical for two different intercept seeds, while the dials differ. The "
    "climb drives the dial; the dial never feeds back")

# ---------------------------------------------------------------- D6: the two old results come back as special cases
# (a) Every entry on one dial k: every entry stays on dial k forever, and the values are the 4.4.20 log on that dial.
# (b) Every entry a shift (dial 0, flat): the intercepts obey b_i(t+1) = b_{i-1}(t) + b_{i+1}(t) - b_i(t-1), the grid
# wave equation on the values themselves.
k = 12345
v0 = [random.randint(0, P - 1) for _ in range(n)]; v1 = [random.randint(0, P - 1) for _ in range(n)]
A = run([((1 + k * v) % P, v) for v in v0], [((1 + k * v) % P, v) for v in v1], 80)
oka = all(dialp(f) in (None, k) for row in A for f in row)
vals = [v0, v1]
for _ in range(80):
    p_, c_ = vals[-2], vals[-1]
    def cK(x, y): return (x + y + k * x * y) % P
    def uK(x): return (-x) * ip(1 + k * x) % P
    vals.append([cK(cK(c_[i - 1], uK(p_[i])), c_[(i + 1) % n]) for i in range(n)])
oka &= all([f[1] for f in A[t]] == vals[t] for t in range(len(A)))
Bf = run([(1, v) for v in v0], [(1, v) for v in v1], 80)
okb = all(f[0] == 1 for row in Bf for f in row)
okb &= all(Bf[t + 1][i][1] == (Bf[t][i - 1][1] + Bf[t][(i + 1) % n][1] - Bf[t - 1][i][1]) % P for t in range(1, 80) for i in range(n))
chk("D6 special-cases", oka and okb, "one dial in, one dial out: every entry stays on dial k and the values are exactly the "
    "4.4.20 log (80 rows mod p); all shifts in: dial 0 everywhere and the values obey the grid wave equation exactly")

# ---------------------------------------------------------------- D7: geometry changes travel inside the light cone
# Change one cell's dial (its slope) in row 1 of a random log. At every later row, the cells whose dial differs are
# within t cells of it, and the edge is reached.
A = run(r0, r1, 25); r1b = list(r1); c0 = 30; r1b[c0] = ((r1[c0][0] * 7) % P, r1[c0][1]); B = run(r0, r1b, 25)
okc = True; edge = True
for t in range(1, 26):
    diff = [i for i in range(n) if A[t][i] != B[t][i]]
    okc &= all(abs(i - c0) <= t - 1 for i in diff)
    edge &= (c0 - (t - 1)) in diff and (c0 + (t - 1)) in diff
chk("D7 cone", okc and edge, "one cell's dial changed: for 24 rows the changed entries lie exactly within the light cone "
    "(one cell per write) and reach its edge both ways")

# ---------------------------------------------------------------- D8: flat is decided by the climb; curvature moves at c
# A flat log (all shifts, dial 0) with a bump of climb split into a left-mover and a right-mover: m_i(t) = f(i - t) g(i + t).
# Dial 0 exactly wherever m = 1, whatever the intercepts: the curved cells are two pulses moving one cell per write, and
# every cell between them is flat again once they have passed.
def f_(x): return 3 if x in (28, 29) else 1
def g_(x): return 5 if x in (31, 32) else 1
b0 = [random.randint(1, P - 1) for _ in range(n)]; b1 = [random.randint(1, P - 1) for _ in range(n)]
A = run([(f_(i) * g_(i), b0[i]) for i in range(n)], [(f_(i - 1) * g_(i + 1), b1[i]) for i in range(n)], 20)
okm = all(A[t][i][0] == f_(i - t) * g_(i + t) % P for t in range(21) for i in range(n))
flat = all((dialp(A[t][i]) == 0) == (A[t][i][0] == 1) for t in range(21) for i in range(n) if A[t][i][1] != 0)
curved_late = [i for i in range(n) if A[20][i][0] != 1]
chk("D8 flat-and-pulses", okm and flat and curved_late == [11, 12, 48, 49], "the climb is exactly f(i - t) g(i + t); a cell is "
    f"flat (dial 0) exactly when its climb is undone (m = 1), for any intercepts; at row 20 the only curved cells are {curved_late}: "
    "two pulses moving apart at one cell per write, flat behind them")

# ---------------------------------------------------------------- D9: no arrow; reversing time now needs a mirror
# Reverse the rows and undo every entry. The sandwich rule gives back a log of the same rule (no arrow). The one-sided
# rule does not, until left and right are swapped as well: with maps from different dials, order matters, so time
# reversal comes paired with a mirror. Neither rule picks a direction (both pass a reversal test).
T = 30
def rev(rows): return [[undop(f) for f in row] for row in reversed(rows)]
def mirror(rows): return [[row[(-i) % n] for i in range(n)] for row in rows]
def obeys(rows, rule): return all(write(rows[t - 1], rows[t], rule) == rows[t + 1] for t in range(1, len(rows) - 1))
S = run(r0, r1, T, "sandwich"); O = run(r0, r1, T, "onesided")
s_rev = obeys(rev(S), "sandwich"); s_plain = obeys(list(reversed(S)), "sandwich")
o_rev = obeys(rev(O), "onesided"); o_both = obeys(mirror(rev(O)), "onesided")
chk("D9 reversal", s_rev and not s_plain and not o_rev and o_both, "30 rows mod p: reversed and undone, the sandwich log obeys "
    "its own rule (reversed without undoing, it does not); the one-sided log obeys its rule only after a left-right mirror "
    "too. Varying dials tie time reversal to a mirror; they don't pick a direction")

json.dump(R, open("results.json", "w"), indent=1)
print(f"{sum(v['pass'] for v in R.values())} of {len(R)} pass")
