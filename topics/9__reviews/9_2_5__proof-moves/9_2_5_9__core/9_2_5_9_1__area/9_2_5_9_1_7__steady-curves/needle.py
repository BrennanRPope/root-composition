"""Page 9.2.5.9.1.7: the needle of a curve, for checks.py and figures.py. Plain Python, floating point (Runge-Kutta)."""
from math import cos, sin, pi


def needle(u, T, lam, n=20000, back=False):
    """z' = lam (u - (u.z) z): where the reading points; returns samples of z and log y0."""
    h = T/n; z = (0.0, 0.0); L = 0.0; out = [(z, L)]
    def f(t, z):
        a = u(T-t) if back else u(t); p = a[0]*z[0]+a[1]*z[1]
        return (lam*(a[0]-p*z[0]), lam*(a[1]-p*z[1]), lam*p)
    for i in range(n):
        t = i*h
        k1 = f(t+1e-12, z); k2 = f(t+h/2, (z[0]+h/2*k1[0], z[1]+h/2*k1[1])); k3 = f(t+h/2, (z[0]+h/2*k2[0], z[1]+h/2*k2[1])); k4 = f(t+h-1e-12, (z[0]+h*k3[0], z[1]+h*k3[1]))
        z = tuple(z[j]+h/6*(k1[j]+2*k2[j]+2*k3[j]+k4[j]) for j in (0, 1)); L += h/6*(k1[2]+2*k2[2]+2*k3[2]+k4[2]); out.append((z, L))
    return out


def bend(t): return (cos(1.5 * sin(t)), sin(1.5 * sin(t)))             # direction at time t; turning at most 1.5


def loop(t): return (cos(2 * pi * t), sin(2 * pi * t))                  # once round a circle in time 1


def out_and_back(t): return bend(t) if t < 2 else tuple(-c for c in bend(4 - t))


def corner(deg):
    a = deg * pi / 180
    return lambda t: (1.0, 0.0) if t < 1 else (cos(a), sin(a))
