"""The net on single scatters: the area the arrows sweep across a moment. Arrows carried along, as in the first test (4.1.7.6, section 4).
Run by hand: python3 net.py kept (needs gcc and numpy; kept, kinds, straight and mean take up to a minute or two each). Writes runs/net_<name>.json."""
import ctypes, json, os, pathlib, subprocess, sys, tempfile, time
import numpy as np
from numpy.ctypeslib import ndpointer
HERE = pathlib.Path(__file__).resolve().parent; RUNS = HERE / "runs"
_SO = pathlib.Path(tempfile.gettempdir()) / f"net_4_1_7_6_{os.getpid()}.so"                      # built from net.c beside this file
subprocess.run(["gcc", "-O3", "-shared", "-fPIC", "-o", str(_SO), str(HERE / "net.c")], check=True); lib = ctypes.CDLL(str(_SO)); _SO.unlink()
D = ndpointer(np.float64, flags="C"); lib.send_along.argtypes = [ctypes.c_int, ndpointer(np.int32, flags="C"), D, D, ctypes.c_double, ctypes.c_double, D, D, D, D]
TURN = np.arctan2(3, 4); RISE = 2 * np.pi; BEAT = np.pi                                          # as in gates.py


def size(half): return 2 * half * TURN, half * half * TURN           # half-width of the start, wait


def scatter(rng, rho, wide, end, speeds=(0.,)):
    """Both light readings of an even random scatter over all that the start can reach, for a clock at rest at each of the speeds."""
    back = RISE + wide; D = [np.sqrt((1 + v) / (1 - v)) for v in speeds]; lo_u = min(-back / d for d in D); lo_v = min(-back * d for d in D); far = max((2 * end + back) * max(d, 1 / d) for d in D)
    n = rng.poisson(rho * (far - lo_u) * (far - lo_v) / 2); return rng.uniform(lo_u, far, n), rng.uniform(lo_v, far, n)


def clock(t, x, wide): return np.where((t < 0) & (t > -RISE) & (abs(x) < wide), (1 - (x / wide) ** 2) * -t * (t + RISE), 0) * np.exp(-1j * t)


def send_along(u, v, start, stop):
    """What comes in at each event and what it sends (hop 1/2)."""
    o = np.argsort(u); n = len(u); rank = np.empty(n, np.int32); rank[np.argsort(v[o])] = np.arange(1, n + 1); z = [np.zeros(n) for _ in range(4)]; j = start[o]
    lib.send_along(n, rank, np.ascontiguousarray(j.real), np.ascontiguousarray(j.imag), complex(stop).real, complex(stop).imag, *z)
    come, sent = np.empty(n, complex), np.empty(n, complex); come[o] = z[0] + 1j * z[1]; sent[o] = z[2] + 1j * z[3]; return come, sent


def lines(u, v, sent, moment):
    """The light lines across a moment, left to right: place, jump of the field, its rate of change."""
    k = ((u + v) / 2 < moment) & (sent != 0); half = sent[k] / 2; place = np.r_[v[k] - moment, moment - u[k]]; o = np.argsort(place); return place[o], np.r_[half, -half][o], np.r_[half, half][o]


def swept(place, jump, rate): f = np.cumsum(jump) - jump / 2; return -(np.conj(f) * rate).imag           # at each line, forward counted positive (this clock's arrow turns clockwise)


def kinds(place, jump, rate, finest=.125):
    """Forward and backward arrows, wave by wave, down to the finest wavelength."""
    box = 2 * (abs(place).max() + 20); k = 2 * np.pi / box * (np.arange(int(box / finest)) + .5); k = np.r_[-k[::-1], k]; P = np.zeros(len(k), complex); R = P.copy()
    for a in range(0, len(place), 4000): e = np.exp(-1j * np.outer(k, place[a:a + 4000])); P += e @ jump[a:a + 4000]; R += e @ rate[a:a + 4000]
    P /= 1j * k; w = np.sqrt(1 + k * k); return k, abs(w * P + 1j * R) ** 2 / (4 * w) / box, abs(w * P - 1j * R) ** 2 / (4 * w) / box


def one(rng, rho, half, more=0., speeds=(0.,)):
    wide, wait = size(half); u, v = scatter(rng, rho, wide, wait + more, speeds); t, x = (u + v) / 2, (v - u) / 2; start = clock(t, x, wide); return u, v, start, *send_along(u, v, start, -1 / rho)


def kept(rng, h, r, m):
    wide, wait = size(h); worst = []; moving = []; side = []
    for _ in range(m):
        u, v, start, come, sent = one(rng, r, h, BEAT, (0., .5)); q = np.array([swept(*lines(u, v, sent, T)).sum() for T in np.linspace(0, wait, 9)]); worst.append(abs(q / q[0] - 1).max())
        d = 3 ** .5; T0 = 1.2 * (wide / 2 + RISE)                                                    # the same scatter for an observer at half the speed of light, once the whole start is past
        if wait > T0: moving.append(max(abs(swept(*lines(u * d, v / d, sent, T)).sum() / q[0] - 1) for T in (T0, wait)))
        turned = send_along(u, v, start, -1 / r + .02j / r)[1]; side.append(abs(swept(*lines(u, v, turned, wait)).sum() / swept(*lines(u, v, turned, 0.)).sum() - 1))
    return dict(scatters=m, worst=max(worst), moving=max(moving) if moving else None, sideways_least=min(side))


def both_kinds(rng, h, r, m):
    wide, wait = size(h); rows = []
    for _ in range(m):
        u, v, _, _, sent = one(rng, r, h); row = []
        for T in (0., wait / 2, wait): ln = lines(u, v, sent, T); q = swept(*ln).sum(); k, a, b = kinds(*ln); row.append([[float(z[abs(k) < 2 * np.pi / fin].sum() / q) for z in (a, b)] for fin in (2., .5, .125)])
        rows.append(row)
    return np.mean(rows, 0).tolist()                                                                 # [moment][finest 2, .5, .125][forward, backward], as shares of the net


def straight(rng, h, r, m):
    wide, wait = size(h); out = []
    for _ in range(m): u, v, _, _, sent = one(rng, r, h); p, j, q = lines(u, v, sent, wait); z = swept(p, j, q); out.append(float(z[abs(p) <= wide + wait / 4].sum() / z.sum()))
    return out


def mean(rng, h, r, m):
    """The net place by place, added over many scatters; and the same share for the arrows' squares."""
    wide, wait = size(h); near = wide + wait / 4; box = np.linspace(-(wide + wait + 7), wide + wait + 7, 41); Z, S, U = [], [], []
    for _ in range(m):
        u, v, _, come, sent = one(rng, r, h, 1.); p, j, q = lines(u, v, sent, wait); z = swept(p, j, q) / r ** 2; Z.append(np.histogram(p, box, weights=z)[0]); S.append([z[abs(p) <= near].sum(), z.sum()])
        t, x = (u + v) / 2, (v - u) / 2; k = (t >= wait) & (t < wait + 1); w = abs(come[k]) ** 2 / r ** 3; U.append([w[abs(x[k]) <= near].sum(), w.sum()])
    S, U = np.array(S), np.array(U); share = S[:, 0].mean() / S[:, 1].mean(); err = lambda y: (np.std(y, 0, ddof=1) / m ** .5)
    return dict(scatters=m, straight=share, error=float(err(S[:, 0] - share * S[:, 1]) / S[:, 1].mean()), squares_straight=U[:, 0].mean() / U[:, 1].mean(), net=S[:, 1].mean(), box=box.tolist(), mean=np.mean(Z, 0).tolist(), err=err(np.array(Z)).tolist())


def picture():
    wide, wait = size(8); u, v, _, _, sent = one(np.random.default_rng(5), 8, 8); T = np.linspace(0, wait, 15); rows = []
    for a in T: ln = lines(u, v, sent, a); k, f, b = kinds(*ln, .5); rows.append([f.sum(), b.sum(), swept(*ln).sum()])
    p, j, q = lines(u, v, sent, wait); box = np.linspace(-(wide + wait + 7), wide + wait + 7, 41); z = swept(p, j, q)
    return dict(times=T.tolist(), rows=(np.array(rows) / rows[0][2]).tolist(), one=(np.histogram(p, box, weights=z)[0] / z.sum()).tolist())


PLAN = dict(kept=(kept, ((4, 2, 20), (4, 8, 20), (4, 32, 10), (8, 2, 20), (8, 8, 20), (8, 32, 10), (8, 128, 4), (16, 2, 6), (16, 8, 4))), kinds=(both_kinds, ((4, 2, 12), (4, 32, 3), (8, 8, 3))),
            straight=(straight, ((4, 2, 20), (4, 8, 20), (4, 32, 10), (8, 2, 20), (8, 8, 20), (8, 32, 12), (8, 128, 4))), mean=(mean, ((4, 2, 6000), (4, 8, 2000), (4, 2000, 3), (8, 8, 700), (8, 32, 100), (8, 1000, 2))), loose=(mean, ((8, 2, 9000),)))
if __name__ == "__main__":
    what = sys.argv[1]; t0 = time.time(); rng = np.random.default_rng([20261228, len(what)])
    if what == "picture": res = picture()
    else: do, runs = PLAN[what]; res = {f"{h},{r}": do(rng, h, r, m) for h, r, m in runs}
    (RUNS / f"net_{what}.json").write_text(json.dumps(res, indent=1)); print(json.dumps({k: {a: b for a, b in v.items() if not isinstance(b, list)} if isinstance(v, dict) else v for k, v in res.items()})[:3000]); print("seconds", round(time.time() - t0))
