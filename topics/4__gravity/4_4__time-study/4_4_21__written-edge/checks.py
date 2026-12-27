# Can the law give the log's written edge a direction, with every write invertible and nothing erased?
# Exact arithmetic (fractions, integers, integers mod a prime) wherever the claim is exact; numeric roots are labelled.
# Element a on dial k is the map y = m x + b with slope m = 1 + k*a and intercept b = a; its lift is m.
import json, cmath, math, random, itertools
from fractions import Fraction as F

random.seed(20261130)
R = {}
def chk(name, ok, info):
    R[name.split()[0]] = {"pass": bool(ok), "check": name, "info": info}
    print(("PASS " if ok else "FAIL ") + name + "  " + info)

P = 1000003
def comp(a, b, k): return a + b + k * a * b               # the law a o_k b
def inv(a, k):     return -a / (1 + k * a)                 # undo element
def compp(a, b, k): return (a + b + k * a * b) % P
def invp(a, k):    return (-a) * pow((1 + k * a) % P, P - 2, P) % P
def rq(): return F(random.randint(-90, 90), random.randint(20, 100))

# ---------------------------------------------------------------- W1: the lopsided write rule, exactly undone
# The next entry is a law composition of the written past: L(t+1) = L(t) o L(t-2). Its undo reads the past back:
# L(t-2) = inv(L(t)) o L(t+1). Nothing is erased: 300 writes mod p, then 300 reads back, recover the seed exactly;
# and 18 writes in exact fractions on three dials do the same.
ok = True
for k in (1, 5, P - 3):
    seed = [random.randint(1, P - 1) for _ in range(3)]
    L = seed[:]
    for _ in range(300): L.append(compp(L[-1], L[-3], k))
    back = L[-3:]                                          # only the last three entries are kept
    for _ in range(300): back.insert(0, compp(invp(back[1], k), back[2], k))
    ok &= back[:3] == seed
okf = True
for k in (F(1), F(-2, 3), F(7, 5)):
    seed = [rq() for _ in range(3)]
    L = seed[:]
    for _ in range(18): L.append(comp(L[-1], L[-3], k))
    back = L[-3:]
    for _ in range(18): back.insert(0, comp(inv(back[1], k), back[2], k))
    okf &= back[:3] == seed
chk("W1 write-and-undo", ok and okf, "L(t+1) = L(t) o L(t-2); keeping only the last three entries, 300 reads back mod p "
    "and 18 in exact fractions return the seed exactly on every dial tried: every write is invertible, nothing erased")

# ---------------------------------------------------------------- W2: the climb obeys Narayana's rule on every dial
# Lifts multiply, so the lifts obey m(t+1) = m(t) m(t-2) exactly, and with integer exponents (m = g^c) the climbs c
# obey c(t+1) = c(t) + c(t-2): Narayana's cows sequence (OEIS A000930). On dial 0 the values themselves obey it.
ok = True
for k in (1, 5, 12345):
    L = [random.randint(1, P - 1) for _ in range(3)]
    for _ in range(80): L.append(compp(L[-1], L[-3], k))
    m = [(1 + k * a) % P for a in L]
    ok &= all(m[t + 1] == m[t] * m[t - 2] % P for t in range(2, len(m) - 1))
c = [1, 1, 1]
for _ in range(17): c.append(c[-1] + c[-3])
ok &= c[:12] == [1, 1, 1, 2, 3, 4, 6, 9, 13, 19, 28, 41]
z = [F(1), F(1), F(1)]
for _ in range(9): z.append(comp(z[-1], z[-3], 0))
ok &= [int(x) for x in z] == c[:12]
chk("W2 Narayana-climb", ok, "lifts obey m(t+1) = m(t)m(t-2) exactly mod p on three dials; climbs obey "
    "c(t+1) = c(t) + c(t-2) (1,1,1,2,3,4,6,9,13,19,28,41: Narayana's cows); on dial 0 the values themselves do")

# ---------------------------------------------------------------- W3: the rule is not its own mirror (exact)
# A linear write rule is time-symmetric (some linear change of variables carries the rule run backward onto itself)
# only if its characteristic polynomial equals its reciprocal, or the reciprocal of p(-x) (that is "undo every other
# entry", the reversal that rescues Fibonacci). For x^3 - x^2 - 1 neither holds.
def recip(p):                      # coefficients high -> low; monic reciprocal x^n p(1/x) / p(0)
    r = p[::-1]; lead = r[0]; return [F(x, 1) / lead for x in r]
def neg(p):                        # monic version of p(-x)
    n = len(p) - 1; q = [x * (-1) ** (n - i) for i, x in enumerate(p)]; return [F(x) / q[0] for x in q]
nar = [1, -1, 0, -1]               # x^3 - x^2 - 1
fib = [1, -1, -1]                  # x^2 - x - 1
wave = [1, -2, 1]                  # (x - 1)^2, one Fourier mode of the 4.4.20 log's climbs is x^2 - 2cos(th) x + 1
sym = lambda p: recip(p) == [F(x) for x in p] or recip(p) == neg(p)
ok = (not sym(nar)) and sym(fib) and sym(wave) and recip(nar) == [1, 0, 1, -1]
chk("W3 not-its-own-mirror", ok, "x^3 - x^2 - 1 has reciprocal x^3 + x - 1 and is matched by neither it nor its p(-x) "
    "form, so no linear relabelling turns the rule run backward into itself; Fibonacci (x^2 - x - 1) and the 4.4.20 "
    "wave log are matched (time-symmetric)")

# ---------------------------------------------------------------- W4: forward one growing mode, backward two (numeric)
# Roots of x^3 - x^2 - 1: one real rho = 1.4656 (the supergolden ratio, a Pisot number) and a complex pair of modulus
# 1/sqrt(rho) = 0.826. Run backward the roots invert: one shrinking mode, two growing. The number of growing
# directions is kept by every continuous relabelling, so forward and backward writing are not the same dynamics.
def roots3(a2, a1, a0):            # numeric roots of x^3 + a2 x^2 + a1 x + a0 by Durand-Kerner
    z = [complex(0.4, 0.9) ** i for i in range(3)]
    for _ in range(200):
        z = [zi - (zi**3 + a2*zi**2 + a1*zi + a0) / math.prod(zi - zj for j, zj in enumerate(z) if j != i) for i, zi in enumerate(z)]
    return z
fw = roots3(-1, 0, -1); bw = [1 / r for r in fw]
rho = max(abs(r) for r in fw)
nf = sum(abs(r) > 1 for r in fw); nb = sum(abs(r) > 1 for r in bw)
ent_f = sum(math.log(abs(r)) for r in fw if abs(r) > 1); ent_b = sum(math.log(abs(r)) for r in bw if abs(r) > 1)
ok = nf == 1 and nb == 2 and abs(rho - 1.465571231876768) < 1e-12 and abs(ent_f - ent_b) < 1e-12
chk("W4 one-way-shape", ok, f"forward: {nf} growing mode (rho = {rho:.6f}), backward: {nb} growing modes "
    f"(modulus {max(abs(r) for r in bw):.4f}); growth rate equal both ways ({ent_f:.4f} = {ent_b:.4f} nats per write, "
    "numeric), so the arrow is in the shape, not the rate")

# ---------------------------------------------------------------- W5: the log shows which way it was written (exact)
# Blind test on exact integer climbs: write 60 entries from a random seed, then hand over the record either as written
# or read backward, without saying which. Test: the ratios of consecutive entries settle (forward reading) or not.
# Criterion: the last seven exact ratios c(t+1)/c(t) all lie within 1e-9 of rho; read backward they swing.
def written_forward(seq):
    tail = seq[-8:]
    if any(x == 0 for x in tail[:-1]): return False
    r = [F(tail[i + 1], tail[i]) for i in range(len(tail) - 1)]
    return all(abs(float(x) - rho) < 1e-9 for x in r)
right = 0; trials = 200
for _ in range(trials):
    c = [random.randint(-50, 50) for _ in range(3)]
    if c == [0, 0, 0]: c = [1, 0, 0]
    for _ in range(60): c.append(c[-1] + c[-3])
    fwd = written_forward(c); bk = written_forward(c[::-1])
    right += (fwd and not bk)
chk("W5 readable-direction", right == trials, f"{right} of {trials} random records: the reading in the written "
    "direction settles onto rho, the reading backward never does, so the record itself shows which way it was "
    "written (exact integers, criterion on exact ratios)")

# ---------------------------------------------------------------- W6: a symmetric rule leaves no trace (exact)
# Fibonacci memory, L(t+1) = L(t) o L(t-1): read backward with every other entry undone, the record is again a record
# of the same rule. So the order of writing is invisible inside it. Same for the 4.4.20 wave log (its H10, H11).
ok = True
for k in (F(1), F(3, 4), F(-2, 5)):
    L = [rq(), rq()]
    for _ in range(12): L.append(comp(L[-1], L[-2], k))
    Rv = [x if i % 2 == 0 else inv(x, k) for i, x in enumerate(L[::-1])]
    ok &= all(Rv[t + 1] == comp(Rv[t], Rv[t - 1], k) for t in range(1, len(Rv) - 1))
c = [random.randint(-40, 40) for _ in range(2)]
for _ in range(40): c.append(c[-1] + c[-2])
d = [x * (-1) ** i for i, x in enumerate(c[::-1])]
okfib = ok and all(d[t + 1] == d[t] + d[t - 1] for t in range(1, len(d) - 1))
n = [random.randint(-40, 40) for _ in range(3)]
for _ in range(40): n.append(n[-1] + n[-3])
def obeys_nar(e): return all(e[t + 1] == e[t] + e[t - 2] for t in range(2, len(e) - 1))
oknar = not any(obeys_nar([x * (s0 if i % 2 == 0 else s1) for i, x in enumerate(n[::-1])])
                for s0 in (1, -1) for s1 in (1, -1))
chk("W6 symmetric-leaves-no-trace", okfib and oknar, "a Fibonacci-memory record read backward with every other "
    "entry undone obeys the same rule exactly, as law elements on three dials and as climbs (writing order invisible); a Narayana record read backward obeys it "
    "under none of the four sign patterns")

# ---------------------------------------------------------------- W7: lopsided memory is the rule, symmetry the exception
# All invertible three-entry rules c(t+1) = a c(t) + b c(t-1) + g c(t-2) with g = +-1 (so the past can be read back)
# and a, b in -4..4: count the ones that are their own mirror.
tot = 0; found = set()
for a, b, g in itertools.product(range(-4, 5), range(-4, 5), (1, -1)):
    tot += 1
    if sym([1, -a, -b, -g]): found.add((a, b, g))
pattern = {(a, b, g) for a, b, g in itertools.product(range(-4, 5), range(-4, 5), (1, -1)) if (g == -1 and b == a) or (g == 1 and b == -a)}
chk("W7 symmetry-is-rare", found == pattern and (1, 0, 1) not in found, f"{len(found)} of {tot} invertible three-entry "
    "rules are their own mirror, exactly those with a palindromic pattern (b = a when g = -1, b = -a when g = +1); "
    f"the other {tot - len(found)}, Narayana's (a, b, g) = (1, 0, 1) among them, show their writing direction")

# ---------------------------------------------------------------- W8: the wall, kept as a bound (exact)
# The wall a = -1/k is the law's absorbing element: w o b = w for every b. The swap u -> 1/u (0 -> 0) of lifts is an
# algebraic symmetry of multiplication that would trade the wall's end for infinity's, but it jumps at the wall:
# lifts 10^-n tend to 0 while their swaps run off. So continuity (geometry) picks a side here, but only through the
# one element that erases (every b lands on w), and only infinitely many steps away.
ok = True
for k in (F(1), F(-3, 2), F(5, 7)):
    w = -1 / k
    ok &= all(comp(w, rq(), k) == w and comp(rq(), w, k) == w for _ in range(20))
sw = lambda u: F(0) if u == 0 else 1 / u
ok &= all(sw(x * y) == sw(x) * sw(y) for x in [F(0)] + [rq() for _ in range(15)] for y in [F(0)] + [rq() for _ in range(15)])
ok &= sw(F(1, 10**30)) == 10**30 and sw(F(0)) == 0
chk("W8 wall-is-a-bound", ok, "the wall absorbs every element on three dials (w o b = b o w = w, exact); the end-swap "
    "u -> 1/u (0 -> 0) respects multiplication but jumps at the wall (10^-30 -> 10^30, 0 -> 0): continuity picks a side, "
    "but by the element that erases")

# ---------------------------------------------------------------- W9: a dial that runs, deterministically (exact)
# A dynamic dial: let k change as the log runs. Each write is still a law element of that instant's dial and
# still invertible, and lifts still multiply, so the climb's bookkeeping is unchanged. A dial rule that is its own
# mirror (k(t+1) = r k(t), undone by r -> 1/r) adds no direction; a lopsided dial rule (k(t+1) = k(t) o k(t-2)) adds
# one, by the same mechanism as W3 moved onto the dial.
ok = True
k = [F(1, 2), F(1, 3), F(2, 5)]
for _ in range(10): k.append(comp(k[-1], k[-3], 1))       # the dial's own lopsided rule, on dial 1
a = [rq() for _ in range(3)]
for t in range(3, 13): a.append(comp(a[-1], a[-3], k[t]))  # each write on that instant's dial
back = a[-3:]
for t in range(12, 2, -1): back.insert(0, comp(inv(back[1], k[t]), back[2], k[t]))
ok &= back[:3] == a[:3]
r = F(3, 2); kk = [F(1, 7)]
for _ in range(12): kk.append(kk[-1] * r)
kr = kk[::-1]
ok &= all(kr[i + 1] == kr[i] * (1 / r) for i in range(12))            # reversed: the same rule with 1/r
kb = k[::-1]
ok &= not all(kb[t + 1] == comp(kb[t], kb[t - 2], 1) for t in range(2, len(kb) - 1))   # lopsided dial: not its mirror
chk("W9 running-dial", ok, "writes on a dial that changes by its own law rule still read back exactly (each step is "
    "that instant's law element); a dial rule k -> rk run backward is the same rule with 1/r (no direction), a "
    "lopsided dial rule carries W3's direction: the dial helps only by the same mechanism")

# ---------------------------------------------------------------- W10: a law field on a causal set, birth order as gauge
# Causal set growth (Rideout-Sorkin) counts the order in which spacelike elements are born as unphysical (label
# invariance). Test what that asks of the law used as a write rule on a causal set: grow a random causal set by
# transitive percolation (12 elements, link probability 0.3), give each new element the law composition of a fixed
# seed with the values of the elements just below it (its links), composed in birth order. Then relabel: 40 random
# birth orders consistent with the causal order. The scalar law (commutative) gives every element the same value in
# every birth order, exactly; the 2x2 matrix law (order matters) does not. So the scalar law is "label invariant" for
# free; the non-commuting law needs a rule for ordering spacelike pasts, which is a hidden universal now.
def mmul(A, B): return tuple(tuple(sum(A[i][r] * B[r][j] for r in range(2)) % P for j in range(2)) for i in range(2))
def madd(A, B): return tuple(tuple((A[i][j] + B[i][j]) % P for j in range(2)) for i in range(2))
def mcomp(A, B, k): return madd(madd(A, B), tuple(tuple(k * x % P for x in row) for row in mmul(A, B)))
nE, pl = 12, 0.3
below = {j: set() for j in range(nE)}
for j in range(nE):
    for i in range(j):
        if random.random() < pl: below[j].add(i)
    for i in list(below[j]): below[j] |= below[i]                # transitive closure
links = {j: {i for i in below[j] if not any(i in below[m] for m in below[j])} for j in range(nE)}
def linear_extension():
    left = set(range(nE)); out = []
    while left:
        ready = [j for j in left if below[j] <= set(out)]
        j = random.choice(ready); out.append(j); left.remove(j)
    return out
def field(order, compose, seed):
    val = {}
    for j in order:
        v = seed
        for i in sorted(links[j], key=order.index): v = compose(v, val[i])
        val[j] = v
    return val
orders = [linear_extension() for _ in range(40)]
seed_s = 7; seed_m = ((3, 1), (4, 1))
fs = [field(o, lambda a, b: compp(a, b, 5), seed_s) for o in orders]
seeds_m = {j: ((random.randint(1, P - 1), random.randint(1, P - 1)), (random.randint(1, P - 1), random.randint(1, P - 1))) for j in range(nE)}
def mfield(order):
    val = {}
    for j in order:
        v = seeds_m[j]
        for i in sorted(links[j], key=order.index): v = mcomp(v, val[i], 1)
        val[j] = v
    return val
fm = [mfield(o) for o in orders]
nlink2 = sum(len(links[j]) >= 2 for j in range(nE))
ok = all(f == fs[0] for f in fs) and any(f != fm[0] for f in fm) and len(set(tuple(o) for o in orders)) > 1
chk("W10 causal-set-field", ok, f"on a random 12-element causal set ({nlink2} elements with two or more links below), "
    f"{len(set(tuple(o) for o in orders))} different birth orders: the scalar law field is identical in all of them "
    "(exact mod p), the 2x2 matrix law field is not; birth order is gauge for the scalar law only")

# ---------------------------------------------------------------- W11 to W13: uneven memory written on a causal set
# A causal set has no positions, only order. So write memory by links: an element's parents are the elements just below
# it, its grandparents their parents, its great-grandparents theirs. Even memory: value = parents o grandparents.
# Uneven memory: value = parents o great-grandparents (skipping the grandparents). Elements with no parents keep a seed.
def sprinkle(n):                                            # n points scattered in a 1+1 causal diamond
    pts = sorted((((u + v) / 2, (v - u) / 2) for u, v in ((random.random(), random.random()) for _ in range(n))))
    return {j: {i for i in range(n) if pts[j][0] - pts[i][0] > abs(pts[j][1] - pts[i][1])} for j in range(n)}
def linksof(bel): return {j: {i for i in bel[j] if not any(i in bel[m] for m in bel[j])} for j in bel}
def upset(par, S):
    r = set()
    for x in S: r |= par[x]
    return r
def memory(par, j, mode):
    G = upset(par, par[j]); return par[j], (G if mode == "even" else upset(par, G))
def law_field(bel, par, order, mode, compose, seeds):
    val = {}
    for j in order:
        P, M = memory(par, j, mode)
        if not P: val[j] = seeds[j]; continue
        v = None
        for i in sorted(P, key=order.index) + sorted(M, key=order.index):
            v = val[i] if v is None else compose(v, val[i])
        val[j] = v
    return val
def extension(bel):
    left = set(bel); out = []
    while left:
        j = random.choice([x for x in left if bel[x] <= set(out)]); out.append(j); left.remove(j)
    return out

# W11: birth order is gauge for the scalar law, not the matrix law, with uneven causal memory
bel = sprinkle(24); par = linksof(bel)
ords = [extension(bel) for _ in range(30)]
sd_s = {j: random.randint(1, P - 1) for j in bel}
sd_m = {j: ((random.randint(1, P - 1), random.randint(1, P - 1)), (random.randint(1, P - 1), random.randint(1, P - 1))) for j in bel}
fs = [law_field(bel, par, o, "uneven", lambda a, b: compp(a, b, 3), sd_s) for o in ords]
fm = [law_field(bel, par, o, "uneven", lambda a, b: mcomp(a, b, 1), sd_m) for o in ords]
chk("W11 causal-memory-gauge", all(f == fs[0] for f in fs) and any(f != fm[0] for f in fm),
    f"uneven memory by links (parents o great-grandparents) on a sprinkled 24-element causal set, "
    f"{len(set(map(tuple, ords)))} birth orders: the scalar law field is identical in all (exact mod p), the 2x2 matrix "
    "law field is not; memory written by links needs no positions and no universal now")

# W12: on a chain the causal rules are exactly W2's Narayana and W6's Fibonacci
chain = {j: set(range(j)) for j in range(16)}; cpar = linksof(chain)
seeds = {0: 1, 1: 0, 2: 0}
def climb_field(bel, par, mode, seeds):
    c = {}
    for j in sorted(bel, key=lambda x: len(bel[x])):
        Pp, M = memory(par, j, mode)
        c[j] = seeds.get(j, 0) if not Pp else sum(c[i] for i in Pp) + sum(c[i] for i in M)
    return c
un = climb_field(chain, cpar, "uneven", {0: 1}); ev = climb_field(chain, cpar, "even", {0: 1})
nar_ = [1, 1, 1]; fib_ = [1, 1]
while len(nar_) < 16: nar_.append(nar_[-1] + nar_[-3])
while len(fib_) < 16: fib_.append(fib_[-1] + fib_[-2])
chk("W12 chain-limit", [un[j] for j in range(16)] == nar_ and [ev[j] for j in range(16)] == fib_,
    "on a chain, parents o great-grandparents gives Narayana's 1,1,1,2,3,4,6,9,... and parents o grandparents gives "
    "Fibonacci, exactly: the causal rules contain W2 and W6")

# W13: on a branching causal set both memories show their direction
# Read a record on the reversed order (children for parents) and ask whether it is a record of the same rule, allowing
# the four sign patterns by height parity (the analogue of undoing every other entry). 20 sprinkled 40-element sets.
def deep(pp, j, mode):                                      # the element's whole memory exists (not cut by the boundary)
    G = upset(pp, pp[j]); return bool(pp[j]) and bool(G) and (mode == "even" or bool(upset(pp, G)))
def holds(bb, pp, f, mode):
    return all(f[j] == sum(f[i] for i in memory(pp, j, mode)[0]) + sum(f[i] for i in memory(pp, j, mode)[1])
               for j in bb if deep(pp, j, mode))
def reversed_ok(bel, par, c, mode):
    abv = {i: {j for j in bel if i in bel[j]} for i in bel}; chi = linksof(abv)
    h = {}
    for j in sorted(bel, key=lambda x: len(bel[x])): h[j] = max([h[i] + 1 for i in par[j]], default=0)
    return any(holds(abv, chi, {j: c[j] * (s0 if h[j] % 2 == 0 else s1) for j in c}, mode) for s0 in (1, -1) for s1 in (1, -1))
# control: the same test passes Fibonacci memory on a chain and fails Narayana memory on a chain
cev = climb_field(chain, cpar, "even", {0: random.randint(1, 9), 1: 0}); cun = climb_field(chain, cpar, "uneven", {0: random.randint(1, 9)})
control = reversed_ok(chain, cpar, cev, "even") and not reversed_ok(chain, cpar, cun, "uneven")
fails = 0; total = 0
for _ in range(20):
    bel = sprinkle(40); par = linksof(bel)
    for mode in ("even", "uneven"):
        c = climb_field(bel, par, mode, {j: random.randint(-9, 9) for j in bel})
        assert holds(bel, par, c, mode)
        total += 1; fails += not reversed_ok(bel, par, c, mode)
chk("W13 branching-shows-direction", control and fails == total, f"control passes (on a chain the test finds Fibonacci's mirror and not Narayana's); {fails} of {total} records (even and uneven memory, 20 sprinkled "
    "causal sets of 40) are records of their rule only in the direction they were grown, under all four sign patterns "
    "(elements whose memory the boundary cuts are skipped both ways): "
    "on a branching causal set even memory shows its direction too; the distinction of W3 to W6 is a chain effect")

json.dump(R, open("results.json", "w"), indent=1)
print(f"{sum(v['pass'] for v in R.values())} of {len(R)} pass")
