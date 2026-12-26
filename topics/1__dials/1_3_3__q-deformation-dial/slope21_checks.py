"""Checks for the slope rule on words that start with 2, 1.  (DRAFT)
Run: python3 slope21_checks.py   (mpmath, numpy)

Question (Nov 27, 2026): does the slope proof extend to words that start with 2, 1?

Unified rule (README section 8). For every word s with s1 >= 2, as q -> 1-,
  zeta_q(s) = zeta(s) + (q - 1) D(s) + o(1 - q),
  D(s) = (w/2) zeta(s) + sum_i (s_i/2 - 1) zeta(s lowered at i) + [s1 = 2] (1/2) zeta(s2, ..., sr),
where any divergent zeta on the right is read with the standard (harmonic, "stuffle") regularization, zeta(1) = T.
The T's always cancel.
Proved: for every word the slope exists and is section 7's D of covered words, combined by Bradley's q-duality
(last entry 1 or 2) or Bradley's generalized q-duality (Ohno's relation; last entry e >= 3, by induction on e).
Checked, not proved in general: that this closed form equals the one-line rule above (to 25 digits, every word
starting 2, 1 up to weight 9).
"""
import json, itertools, numpy as np, mpmath as mp
mp.mp.dps = 30
res = []
def ok(name, c, note=""):
    res.append({"id": name, "pass": bool(c), "note": note}); print(("PASS " if c else "FAIL ") + name + (("  [" + note + "]") if note else ""))

# ---------- tools ----------
def comp_to_word(s):                      # top-first letters: x0 = 0, x1 = 1
    w = []
    for si in s: w += [0]*(si - 1) + [1]
    return w
def word_to_comp(w):
    s, c = [], 0
    for a in w:
        c += 1
        if a == 1: s.append(c); c = 0
    assert c == 0
    return tuple(s)
def dual(s): return word_to_comp([1 - a for a in reversed(comp_to_word(s))])
_li = {}
def li_half(s, N=130):
    """multiple polylog Li_s(1/2) = sum_{n1 > ... > nk} 2^-n1 / prod n_i^s_i"""
    if s in _li: return _li[s]
    if not s: return mp.mpf(1)
    cur = [mp.mpf(1)]*(N + 1)
    for j, sj in enumerate(reversed(s)):
        last = j == len(s) - 1; nxt = [mp.mpf(0)]*(N + 1); run = mp.mpf(0)
        for n in range(1, N + 1):
            nxt[n] = run; run += cur[n]*mp.mpf(n)**(-sj)*(mp.mpf(2)**(-n) if last else 1)
        cur = nxt
    _li[s] = run; return run
def zconv(s):
    """convergent MZV by splitting the iterated integral at 1/2 (Chen); top part via t -> 1 - t"""
    s = tuple(s)
    if not s: return mp.mpf(1)
    w = comp_to_word(s); tot = mp.mpf(0)
    for j in range(len(w) + 1):
        top = [1 - a for a in reversed(w[:j])]; bot = w[j:]
        tot += li_half(word_to_comp(top) if top else ())*li_half(word_to_comp(bot) if bot else ())
    return tot
def stuffle(a, b):
    if not a: return {b: 1}
    if not b: return {a: 1}
    out = {}
    for x, y, head in ((a[1:], b, a[0]), (a, b[1:], b[0]), (a[1:], b[1:], a[0] + b[0])):
        for w, c in stuffle(x, y).items(): out[(head,) + w] = out.get((head,) + w, 0) + c
    return out
def padd(p, q, c=1):
    r = dict(p)
    for k, v in q.items(): r[k] = r.get(k, 0) + c*v
    return r
_reg = {}
def zreg(s):
    """harmonic-regularized MZV as a polynomial in T = zeta(1) (dict degree -> value); zero letters removed exactly"""
    s = tuple(s)
    if s in _reg: return _reg[s]
    if 0 in s:
        i = s.index(0); a = s[i - 1]; assert i >= 1
        if i == len(s) - 1:                                   # (.., a, 0) = (.., a-1) - (.., a)
            r = padd(zreg(s[:i-1] + (a - 1,)), zreg(s[:i-1] + (a,)), -1)
        else:                                                 # (.., a, 0, b, ..) = (.., a-1, b, ..) - (.., a, b-1, ..) - (.., a, b, ..)
            b, tl = s[i + 1], s[i + 2:]
            r = padd(padd(zreg(s[:i-1] + (a - 1, b) + tl), zreg(s[:i-1] + (a, b - 1) + tl), -1), zreg(s[:i-1] + (a, b) + tl), -1)
    elif not s or s[0] >= 2:
        r = {0: zconv(s)}
    else:                                                     # leading 1s: zeta(1)*zeta(rest) = stuffle, solved for s
        a = next((i for i, x in enumerate(s) if x != 1), len(s))
        st = stuffle((1,), s[1:]); assert st[s] == a
        r = {k + 1: v for k, v in zreg(s[1:]).items()}
        for w, c in st.items():
            if w != s: r = padd(r, zreg(w), -c)
        r = {k: v/a for k, v in r.items()}
    _reg[s] = r; return r
def D(s, front=True):
    s = tuple(s); tot = {0: mp.mpf(sum(s))/2*zconv(s)}
    for i, si in enumerate(s):
        if si != 2: tot = padd(tot, zreg(s[:i] + (si - 1,) + s[i+1:]), mp.mpf(si)/2 - 1)
    if front and s[0] == 2: tot = padd(tot, zreg(s[1:]), mp.mpf(1)/2)
    return tot
def brad(w, q):
    Nmax = int(90/(1 - q)) + 10; acc = np.ones(Nmax)
    qn = np.exp(np.arange(1, Nmax + 1, dtype=np.float64)*np.log(q))
    for S in reversed(w):
        L = (1 - q)**S*qn**(S - 1)/(1 - qn)**S*acc; acc = np.concatenate([[0.0], np.cumsum(L)[:-1]])
    return float(np.sum(L))
def slope(w, Z):                          # Richardson on (zeta - zeta_q)/(1 - q) at 1 - q = 2e-3 ... 2.5e-4
    hs = [2e-3, 1e-3, 5e-4, 2.5e-4]; s = [(Z - brad(w, 1 - h))/h for h in hs]
    R1 = [2*s[i+1] - s[i] for i in range(3)]; return (4*R1[2] - R1[1])/3

if __name__ == "__main__":
    z = mp.zeta
    # Q1 the MZV evaluator
    known = {(2,): z(2), (2, 1): z(3), (3, 1): mp.pi**4/360, (2, 3): 4.5*z(5) - 2*z(2)*z(3),
             (3, 3): (z(3)**2 - z(6))/2, (2, 4): mp.mpf(25)/12*z(6) - z(3)**2, (4, 2): z(3)**2 - mp.mpf(4)/3*z(6), (2, 2, 2): mp.pi**6/5040}
    err = max(abs(zconv(k) - v) for k, v in known.items())
    ok("Q1 MZVs by splitting the iterated integral at 1/2 match 8 known values", err < 1e-25, f"largest error {mp.nstr(err, 3)}")
    # Q2 Bradley's q-duality holds at finite q (Bradley 2005, Cor. 3)
    pairs = [(2, 1), (2, 1, 1), (2, 1, 2), (2, 1, 1, 2), (2, 1, 2, 1), (2, 1, 4), (2, 2, 1), (3, 1, 2), (2, 1, 3)]
    e2 = max(abs(brad(w, q) - brad(dual(w), q)) for w in pairs for q in (0.9, 0.99))
    ok("Q2 Bradley's q-duality zeta_q(s) = zeta_q(dual s) at q = 0.9, 0.99 for 9 words", e2 < 1e-13, f"largest gap {e2:.1e}")
    # Q3 the T's cancel for every word starting 2, 1 of weight <= 8
    W21 = [w for r in range(2, 9) for w in itertools.product(range(1, 8), repeat=r) if w[:2] == (2, 1) and sum(w) <= 9]
    Ds = {w: D(w) for w in W21}
    tmax = max(abs(v) for d in Ds.values() for k, v in d.items() if k > 0)
    ok(f"Q3 in the rule for all {len(W21)} words starting 2, 1 of weight <= 9, every power of T = zeta(1) cancels", tmax < 1e-25, f"largest T coefficient {mp.nstr(tmax, 3)}")
    # Q4 the unified rule against measured slopes
    rows = []
    for w in W21:
        m = slope(w, float(zconv(w))); p = float(Ds[w][0]); rows.append((w, m, p, w[-1] <= 2))
    g4 = max(abs(m - p) for _, m, p, _ in rows)
    ok(f"Q4 the rule matches the slope measured from the q-series for all {len(rows)} words starting 2, 1 (weight <= 9)", g4 < 1e-8, f"largest gap {g4:.1e}")
    # Q5 covered words: the rule equals section 7's rule on the dual word, to 25 digits
    cov = [w for w in W21 if w[-1] <= 2]
    e5 = max(abs(Ds[w][0] - D(dual(w))[0]) for w in cov)
    assert all(dual(w)[:2] != (2, 1) and dual(w)[0] >= 2 for w in cov)
    ok(f"Q5 for the {len(cov)} words ending in 1 or 2 (weight <= 9), the dual word is covered by section 7 and gives the same slope", e5 < 1e-25, f"largest difference {mp.nstr(e5, 3)}")
    # Q6 section 7's rule respects duality on its own words
    S7 = [w for r in range(1, 7) for w in itertools.product(range(1, 7), repeat=r)
          if w[0] >= 2 and w[:2] != (2, 1) and sum(w) <= 8 and dual(w)[:2] != (2, 1)]
    e6 = max(abs(D(w)[0] - D(dual(w))[0]) for w in S7)
    ok(f"Q6 section 7's rule gives dual words the same slope ({len(S7)} words, weight <= 8)", e6 < 1e-25, f"largest difference {mp.nstr(e6, 3)}")
    # Q7 the lattice form: zeta_q(s) = u^w t^r sum_c prod binom(c_i, s_i - 1)... prod_j 1/(e^(C_j t) - 1)
    from math import comb
    def lattice(s, q, K=700):
        t = -np.log(q); u = (1 - q)/t; c = np.arange(K); phi = np.zeros(K); phi[1:] = 1/np.expm1(c[1:]*t)
        A = None
        for j, sj in enumerate(s):
            P = np.array([comb(int(k), sj - 1) for k in c], dtype=float)*t**(sj - 1)   # binom(c, s-1) = prod (y - l t)/(s-1)!, y = c t
            A = P*phi if A is None else np.convolve(A, P)[:K]*phi
        return u**sum(s)*t**len(s)*A.sum()
    e7 = max(abs(lattice(s, q) - brad(s, q)) for s in [(2,), (3,), (2, 1), (2, 1, 3), (3, 1, 2), (2, 2, 1)] for q in (0.8, 0.9))
    ok("Q7 exact lattice form: Bradley's zeta_q is a Riemann sum with mesh t = -log q of the standard integral for zeta(s) (6 words, q = 0.8, 0.9)", e7 < 1e-10, f"largest gap {e7:.1e}")
    # Q8 the 1/2 is the Euler-Maclaurin boundary term B1 = -1/2 = zeta(0), and the area of section 7
    g = lambda x: 1/(4*mp.sinh(x/2)**2) - 1/x**2
    e8 = max(abs(mp.quad(lambda x: x**(s - 1)*g(x), [0, 1, 10, mp.inf]) - mp.gamma(s)*mp.zeta(s - 1)) for s in (1, mp.mpf(1.5), mp.mpc(1, 3)))
    em = abs(sum(mp.mpf(1)/1000*(k/mp.mpf(1000))/mp.expm1(k/mp.mpf(1000)) for k in range(1, 60001)) - mp.pi**2/6 + mp.mpf(1)/2000)   # t sum_{k>=1} f(kt) = int f - (t/2) f(0) + O(t^2), f(y) = y/(e^y - 1), int f = zeta(2), f(0) = 1
    ok("Q8 the 1/2: B1 = zeta(0) = -1/2 is the Euler-Maclaurin boundary term (s = 2 Riemann sum) and the area of section 7 (Mellin of g is Gamma(s)zeta(s-1))",
       e8 < 1e-12 and float(mp.zeta(0)) == -0.5 and em < 1e-7, f"Mellin gap {mp.nstr(e8, 3)}; boundary-term gap {mp.nstr(em, 3)}")
    # Q9 control: drop the front-2 term, or the lowered-1 term, and the T's no longer cancel
    bad1 = all(any(abs(v) > 1e-3 for k, v in D(w, front=False).items() if k > 0) for w in W21)
    def D_nolow1(s):
        d = D(s)
        return padd(d, zreg(s[:1] + (0,) + s[2:]), mp.mpf(1)/2)
    bad2 = all(any(abs(v) > 1e-3 for k, v in D_nolow1(w).items() if k > 0) for w in W21)
    ok("Q9 negative control: without the front-2 term, or without the lowered 1 in place 2, a divergent T is left for every word", bad1 and bad2)
    # Q10 Bradley's generalized q-duality (Ohno's relation) at finite q: sum_{|c|=m} zeta_q(p + c) = same for the dual p'
    def comps(m, r):
        if r == 1: yield (m,); return
        for i in range(m + 1):
            for rest in comps(m - i, r - 1): yield (i,) + rest
    def Zsum(p, m, f): return sum(f(tuple(a + b for a, b in zip(p, c))) for c in comps(m, len(p)))
    ohno = [((2, 1, 2), 1), ((2, 1, 1, 2), 2), ((2, 1, 2), 2), ((3, 1, 2), 1), ((2, 1, 2, 2), 1), ((2, 2), 3)]
    e10 = max(abs(Zsum(p, m, lambda w: brad(w, q)) - Zsum(dual(p), m, lambda w: brad(w, q))) for p, m in ohno for q in (0.9, 0.99))
    ok("Q10 Bradley's generalized q-duality (Ohno's relation) holds at q = 0.9, 0.99 for 6 cases (m = 1 to 3)", e10 < 1e-13, f"largest gap {e10:.1e}")
    # Q11 the induction: every word starting 2, 1 gets its slope from covered words, and that equals the rule
    def covered7(w): return len(w) == 1 or w[0] >= 3 or w[1] >= 2
    memo = {}
    def proved(w):
        if covered7(w): return D(w)[0]
        if w in memo: return memo[w]
        e = w[-1]
        if e <= 2:
            assert covered7(dual(w)); val = D(dual(w))[0]
        else:
            p = w[:-1] + (2,); m = e - 2; pd = dual(p)
            assert all(covered7(tuple(a + b for a, b in zip(pd, c))) for c in comps(m, len(pd)))      # right side: all covered
            val = Zsum(pd, m, lambda u: D(u)[0])
            for c in comps(m, len(p)):
                u = tuple(a + b for a, b in zip(p, c))
                if u != w:
                    assert covered7(u) or u[-1] < e                                                   # left side: covered or smaller last entry
                    val -= proved(u)
        memo[w] = val; return val
    e11 = max(abs(proved(w) - Ds[w][0]) for w in W21)
    nopen = sum(1 for w in W21 if w[-1] >= 3)
    ok(f"Q11 induction on the last entry gives every word starting 2, 1 a proved slope from section 7's words; it equals the rule for all {len(W21)} words up to weight 9 ({nopen} end in 3 or more)",
       e11 < 1e-25, f"largest difference {mp.nstr(e11, 3)}")
    json.dump({"checks": res, "slopes": [{"word": list(w), "measured": m, "rule": p, "proved": c} for w, m, p, c in rows]},
              open("slope21_checks.json", "w"), indent=1)
    print(f"{sum(r['pass'] for r in res)}/{len(res)} pass")
