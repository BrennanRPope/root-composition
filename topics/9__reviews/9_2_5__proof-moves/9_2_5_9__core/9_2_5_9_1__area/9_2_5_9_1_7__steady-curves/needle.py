"""Page 9.2.5.9.1.7: the needle of a curve, for checks.py and figures.py. Plain Python, floating point (Runge-Kutta)."""
from math import cos, sin, pi, cosh, sinh, sqrt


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


def there_and_back(u, v, w, n=3000):
    """The size of the reading of a walk along u and back along v, at squared strength w of either sign. u and v give (step x, step y)
    for i = 0 .. n-1; every step is a straight piece, taken exactly."""
    y, a, b = 1.0, 0.0, 0.0
    for dx, dy in [u(i) for i in range(n)] + [tuple(-c for c in v(i)) for i in range(n - 1, -1, -1)]:
        d = sqrt(dx*dx + dy*dy); r = sqrt(abs(w))
        if d == 0: continue
        c, s = (cosh(r*d), sinh(r*d)/r) if w > 0 else (cos(r*d), sin(r*d)/r) if w < 0 else (1.0, d)
        ex, ey = dx/d, dy/d; p = a*ex + b*ey
        y, p2 = c*y + w*s*p, c*p + s*y
        a, b = a + (p2 - p)*ex, b + (p2 - p)*ey
    return y


def by_clock(u, T, clock, n=3000):
    """The steps of the walk with direction u and speed 1, read off at the times clock(0) = 0, ..., clock(1) = T."""
    m = 20000; P = [(0.0, 0.0)]
    for i in range(m): c = u((i + .5)*T/m); P.append((P[-1][0] + c[0]*T/m, P[-1][1] + c[1]*T/m))
    def at(t): x = min(max(t/T, 0), 1)*m; i = min(int(x), m - 1); f = x - i; return tuple(P[i][k] + f*(P[i+1][k] - P[i][k]) for k in (0, 1))
    S = [at(clock(i/n)) for i in range(n + 1)]
    return lambda i: (S[i+1][0] - S[i][0], S[i+1][1] - S[i][1])
