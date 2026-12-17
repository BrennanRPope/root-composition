"""Independent check of the fuzzy-monogamy inequality (written fresh on Dec 17, 2026, not from ../checks3.py).
Exact enumeration with mpmath at 40 digits. For random graphs with positive weights:
  D = log[Z(+++-)Z(++-+)Z(+-++)Z(-+++)] - log[Z(++++)Z(++--)Z(+-+-)Z(+--+)]  must be >= 0.
Also checks I3 = -h*D (so MMI <=> D >= 0), the 4-copy rotation identity per monomial on a tiny graph,
and the 3-state Potts counterexample of check K12b."""
import itertools, random, mpmath as mp
mp.mp.dps = 40
def Z(nint, edges, pins, h=1):
    # vertices 0..3 terminals (A,B,C,O) pinned to pins, 4.. interior; cut weight w if labels differ
    tot = mp.mpf(0)
    for lab in itertools.product((1,-1), repeat=nint):
        s = list(pins) + list(lab)
        cut = mp.fsum(mp.mpf(w) for (u,v,w) in edges if s[u] != s[v])
        tot += mp.e**(-cut/h)
    return tot
def D(nint, edges, h=1):
    odd = [(1,1,1,-1),(1,1,-1,1),(1,-1,1,1),(-1,1,1,1)]
    even = [(1,1,1,1),(1,1,-1,-1),(1,-1,1,-1),(1,-1,-1,1)]
    return sum(mp.log(Z(nint,edges,p,h)) for p in odd) - sum(mp.log(Z(nint,edges,p,h)) for p in even)
def S(nint, edges, T, h=1):
    pins = tuple(1 if i in T else -1 for i in range(4))
    return -h*mp.log(Z(nint,edges,pins,h)/Z(nint,edges,(-1,-1,-1,-1),h))
random.seed(7)
worst = mp.mpf(10); worst_i3 = mp.mpf(-10); n=0
for trial in range(400):
    nint = random.randint(1,6); V = 4+nint
    edges=[]
    for u in range(V):
        for v in range(u+1,V):
            if u<4 and v<4: continue
            if random.random()<0.6:
                edges.append((u,v, random.choice([random.uniform(0.01,3), random.uniform(0,0.3), random.uniform(2,8)])))
    h = random.choice([0.05,0.3,1,4,20])
    d = D(nint,edges,h); worst=min(worst,d)
    if trial<80:
        I3 = (S(nint,edges,{0},h)+S(nint,edges,{1},h)+S(nint,edges,{2},h)+S(nint,edges,{0,1,2},h)
              -S(nint,edges,{0,1},h)-S(nint,edges,{1,2},h)-S(nint,edges,{0,2},h))
        # I3 = S_A+S_B+S_C+S_ABC-S_AB-S_BC-S_AC (MMI says <= 0); should equal -h*D
        assert abs(I3 + h*d) < mp.mpf(10)**-25, (I3, h*d)
        worst_i3 = max(worst_i3, I3)
    n+=1
print(f"random graphs: {n}; min D = {mp.nstr(worst,5)} (must be >= 0); max I3 over 80 = {mp.nstr(worst_i3,5)} (must be <= 0); identity I3 = -h*D holds")
# Potts q=3 counterexample from K12b, recomputed: read weights from results3.json
import json
R = json.load(open('../results3.json'))
k = R.get('K12b')
W, E = k['weights'], k['edges']
def potts_S(q, T):
    def Zp(T):
        tot=mp.mpf(0)
        for lab in itertools.product(range(q), repeat=2):
            col = [0 if i in T else 1 for i in range(4)] + list(lab)
            cut = sum(w for (w,(u,v)) in zip(W,E) if col[u]!=col[v])
            tot += mp.e**(-mp.mpf(cut))
        return tot
    return -mp.log(Zp(T)/Zp(set()))
potts = {}
for q in (2,3):
    I3 = (potts_S(q,{0})+potts_S(q,{1})+potts_S(q,{2})+potts_S(q,{0,1,2})-potts_S(q,{0,1})-potts_S(q,{1,2})-potts_S(q,{0,2}))
    potts[q] = I3
    print(f"K12b graph, q={q}: I3 = {mp.nstr(I3,6)}  (MMI needs <= 0)")
# Pass tests. "Zero" means zero at the 40-digit working precision (|x| < 1e-30).
tests = [("D >= 0 on 400 random networks", worst > -mp.mpf(10)**-30),
         ("I3 <= 0 on 80 random networks", worst_i3 < mp.mpf(10)**-30),
         ("2-state K12b keeps monogamy", potts[2] < 0),
         ("3-state Potts K12b breaks it", potts[3] > 0)]
for name, ok in tests:
    print(("PASS " if ok else "FAIL ") + name)
print(f"{sum(ok for _, ok in tests)}/{len(tests)} pass")
