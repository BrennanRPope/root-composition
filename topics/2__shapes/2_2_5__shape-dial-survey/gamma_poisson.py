"""Lee-Yang l^p: the real transform is a Poisson blend of the Gamma helix (Dec 10, 2026). Numerical (mpmath + ball values).

With f(z) = Gamma(a) Gamma(1 + z)/Gamma(1 + a + z) (so the Gamma helix is m_hat(s) = f(is)) and lambda = i s p,
    Phi_hat(s) = sum_n e^(-lambda) lambda^n/n! f(n/p)                                              (exact)
(expand exp(i s p e^(-u/p)) in powers of e^(-u/p) inside Phi_hat = int mu(u) exp(-i s p (1 - e^(-u/p))) du, and use
Euler's Beta integral for each power). This is the Szasz-Mirakyan (Poisson) average of f, taken at the imaginary point is.
The Cahen-Mellin integral turns the sum into one contour integral of Gamma functions,
    Phi_hat(s) = e^(-lambda) (1/2 pi i) int_(c) Gamma(w) (-lambda)^(-w) f(-w/p) dw,   0 < c < p,
whose kernel is a bell curve of width sqrt(s p) around w = -lambda. Completing the square gives the closed form
    Phi_hat(s)/m_hat(s)  ~  exp(i s h'(is)^2/(2p)),   h'(z) = psi(1 + z) - psi(1 + a + z)   (digamma),
the bell-curve (central limit) term of the Poisson blend; as p grows with s/p fixed it tends to the hand-derived limit
(gamma_limit.py). This script checks, at sampled points only:
  1. the Poisson identity against the certified values of gamma_rouche_cert.py;
  2. how far the true ratio is from the closed form: p * sup_s |ratio - closed form| stays near 1.15 (no log factor);
  3. the largest gap |closed form - 1| (it stays under the limit's 0.617).
Run: python3 gamma_poisson.py   (about a minute)
"""
import sys, os, numpy as np, mpmath as mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gamma_rouche_cert as G

def closed(p, c, s):
    a = p - c; hp = complex(mp.digamma(1 + 1j*s) - mp.digamma(1 + a + 1j*s))
    return np.exp(1j*s*hp*hp/(2*p))

def ratio(p, c, s):
    D, M, V = G.center_values(p, c, s, 40); q = D/M
    return complex(float(q.real.mid()), float(q.imag.mid())) + 1

def poisson(p, c, s):
    mp.mp.dps = 80; a = mp.mpf(p) - c; lam = 1j*mp.mpf(s)*p
    f = lambda z: mp.gamma(a)*mp.gamma(1 + z)/mp.gamma(1 + a + z)
    v = mp.exp(-lam)*mp.nsum(lambda n: lam**n/mp.factorial(n)*f(n/mp.mpf(p)), [0, mp.inf]); mp.mp.dps = 15
    return complex(v)

if __name__ == '__main__':
    print('1. Poisson identity: sum_n e^-lambda lambda^n/n! f(n/p) against the certified Phi_hat')
    for p, c, s in [(10, 0.5, 3.0), (20, 0, 6.8), (30, 1, 2.0)]:
        D, M, V = G.center_values(p, c, s, 40); ph = D + M
        ph = complex(float(ph.real.mid()), float(ph.imag.mid())); ps = poisson(p, c, s)
        print('   p=%g c=%g s=%g: relative difference %.1e' % (p, c, s, abs(ps - ph)/abs(ph)))
    sig = np.exp(np.linspace(np.log(0.01), np.log(30), 40))
    print('2-3. over s = sigma p, sigma in [0.01, 30] (40 points), c in {0, 1}')
    for p in [10, 20, 50, 100, 200, 400, 800]:
        e = g = m = 0
        for c in [0, 1]:
            for x in sig:
                s = p*x; r = ratio(p, c, s); k = closed(p, c, s)
                e = max(e, abs(r - k)); g = max(g, abs(r - 1)); m = max(m, abs(k - 1))
        print('   p=%4d: p*sup|ratio - closed form| = %.3f   sup gap %.4f   sup |closed form - 1| %.4f' % (p, p*e, g, m))
        sys.stdout.flush()
