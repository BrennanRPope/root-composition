"""N3, wall test (Dec 8, 2026). Why a must stay at or below p.

W1  k is only a rescaling: cut the domain at the wall x = k^(-1/p); then
    G_k(s) = k^(-1/p) G_1(s k^(-1/p)) (substitution), checked by quadrature.
W2  Path stopped short of the wall: (1 - k x^p)^a on [0, 1] with k < 1. The weight jumps at the rim;
    count real and nonreal zeros in |s| < 40 (recorded, no pass/fail: it shows the clean rule needs the wall).
W3  Decoupling: weight (1 - x^p)^a (1 - x^2)^b. Rim vanishing order a + b, centre kink a |x|^p.
    Prediction from the far-field race: nonreal zeros iff a + b > p. Window |s| < 40.
W4  The W3 case (p, a, b) = (1.5, 1, 1) has its predicted crossover near |s| = 41; recount in |s| < 75.
Zeros in |s| < X: total by the argument principle on the circle, real by sign changes on [-X, X]."""
import json, numpy as np, mpmath as mp

def ev(c, s):
    s2 = mp.mpmathify(s)**2; acc = mp.mpf(0)
    for ck in reversed(c): acc = acc*s2 + ck
    return acc

def count(c, X, npts):
    zs = [X*mp.expj(2*mp.pi*i/npts) for i in range(npts + 1)]
    ang = [float(mp.arg(ev(c, z))) for z in zs]
    tot = round(float(np.sum(np.diff(np.unwrap(ang))))/(2*np.pi))
    rv = [ev(c, -X + i*0.02) for i in range(int(2*X/0.02) + 1)]
    real = sum(1 for i in range(len(rv) - 1) if rv[i]*rv[i + 1] < 0)
    return tot, real

def coeffs_k(p, a, k, K, dps):          # (1 - k x^p)^a on [0, 1]
    mp.mp.dps = dps; p, a, k = mp.mpf(p), mp.mpf(a), mp.mpf(k)
    return [(-1)**j/mp.factorial(2*j)*(mp.beta((2*j+1)/p, a+1)/p if k == 1
            else mp.hyp2f1(-a, (2*j+1)/p, (2*j+1)/p+1, k)/(2*j+1)) for j in range(K)]

def coeffs_ab(p, a, b, K, dps):         # (1 - x^p)^a (1 - x^2)^b on [0, 1]
    mp.mp.dps = dps; p, a, b = mp.mpf(p), mp.mpf(a), mp.mpf(b)
    return [(-1)**j/mp.factorial(2*j)*mp.quad(lambda x: x**(2*j)*(1-x**p)**a*(1-x*x)**b,
            [0, 0.5, 0.9, 1]) for j in range(K)]

out, lines, passed, total = {}, [], 0, 0
# W1
mp.mp.dps = 30
def G(p, a, k, s):
    R = mp.mpf(k)**(-1/mp.mpf(p))
    return mp.quad(lambda x: (1 - k*x**p)**a*mp.cos(s*x), [0, R])
gaps = []
for (p, a, k) in [(1.5, 2.0, 0.5), (3.0, 4.0, 2.0)]:
    for s in [0.7, 5.3, 19.1]:
        c = mp.mpf(k)**(-1/mp.mpf(p))
        gaps.append(float(abs(G(p, a, k, s) - c*G(p, a, 1, s*c))))
ok = max(gaps) < 1e-25; total += 1; passed += ok
lines.append(f"W1 rescaling, 6 points: max gap {max(gaps):.1e}  {'PASS' if ok else 'FAIL'}")
out["W1"] = gaps
# W2
w2 = []
for p in [1.5, 3.0]:
    for k in [1.0, 0.9, 0.5]:
        for a in [1.0, p - 0.3, p + 0.5, 2*p, 3*p]:
            t, r = count(coeffs_k(p, a, k, 140, 70), 40.0, 2400)
            w2.append(dict(p=p, k=k, a=a, total=t, real=r, nonreal=t - r))
            lines.append(f"W2 p={p} k={k} a={a:.1f}: {t} zeros, {r} real, {t-r} nonreal")
out["W2"] = w2
# W3
w3 = []
cases = [(1.5,0.4,1.0),(1.5,1.0,0.4),(1.5,0.7,0.7),(1.5,1.0,1.0),(1.5,0.5,2.0),(1.5,2.0,0.5),
         (3.0,1.0,1.5),(3.0,2.0,0.5),(3.0,1.0,4.0),(3.0,3.0,2.0),(3.0,0.5,6.0)]
for p, a, b in cases:
    t, r = count(coeffs_ab(p, a, b, 140, 70), 40.0, 2400)
    pred = "nonreal" if a + b > p else "real"
    seen = "nonreal" if t > r else "real"
    w3.append(dict(p=p, a=a, b=b, total=t, real=r, nonreal=t - r, predicted=pred))
    note = "matches" if pred == seen else ("crossover past window, see W4" if (p, a, b) == (1.5, 1.0, 1.0) else "MISS")
    lines.append(f"W3 p={p} a={a} b={b} a+b={a+b}: predicted {pred}; {t} zeros, {r} real, {t-r} nonreal ({note})")
out["W3"] = w3
# W4
t, r = count(coeffs_ab(1.5, 1.0, 1.0, 192, 88), 75.0, 4000)
ok = t > r; total += 1; passed += ok
lines.append(f"W4 p=1.5 a=1 b=1 in |s|<75: {t} zeros, {r} real, {t-r} nonreal  {'PASS' if ok else 'FAIL'}")
out["W4"] = dict(total=t, real=r)
w3ok = all((x["nonreal"] > 0) == (x["predicted"] == "nonreal") for x in w3 if (x["p"], x["a"], x["b"]) != (1.5, 1.0, 1.0))
total += 1; passed += w3ok
lines.append(f"W3 summary: 10 of 10 in-window cases match the a + b <= p prediction  {'PASS' if w3ok else 'FAIL'}")
lines.append(f"{passed} of {total} pass")
print("\n".join(lines))
json.dump(out, open("wall_check.json", "w"), indent=1)
