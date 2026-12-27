"""Gates on randomly scattered events: do the paths near the straight path decide the total? The arrows carried along (first test of 4.1.7.6).
Run by hand: python3 gates.py main (needs gcc and numpy; big, extra and again take minutes). Writes runs/gates_<name>.json."""
import ctypes, json, pathlib, subprocess, sys, tempfile, time
import numpy as np
from numpy.ctypeslib import ndpointer
HERE = pathlib.Path(__file__).resolve().parent; RUNS = HERE / "runs"
_SO = pathlib.Path(tempfile.gettempdir()) / "gates_4_1_7_6.so"                       # built from gates.c beside this file
if not _SO.exists(): subprocess.run(["gcc", "-O3", "-march=native", "-ffast-math", "-fopenmp", "-shared", "-fPIC", "-o", str(_SO), str(HERE / "gates.c"), "-lm"], check=True)
P = ndpointer(np.float32, flags="C"); lib = ctypes.CDLL(str(_SO))
lib.run.argtypes = [ctypes.c_int, P, P, P, P, ctypes.c_float, ctypes.c_float, ctypes.c_int, P, P, P, P]
TURN = np.arctan2(3, 4); BEAT = np.pi; RISE = 2 * np.pi              # one tile step in the clock's own units; the slab at the end; how long the start takes
f4 = lambda z: np.ascontiguousarray(z, np.float32)


def size(half): return 2 * half * TURN, half * half * TURN           # half-width of the start, wait: as on the tiles


def add_up(t, x, start, rho, wait, gate, speed=0., stops=4):
    """Events in order of time -> arrows of all paths, and of those through the gates (hop 1/2, stop -1/rho)."""
    T = wait * np.arange(1, stops + 1) / stops; out = np.zeros(4 * len(t), np.float32)
    lib.run(len(t), f4(t), f4(x), f4(start.real), f4(start.imag), .5, -1 / rho, stops, f4(T), f4(speed * T), f4(gate * np.ones(stops)), out)
    out = out.reshape(4, -1); return out[0] + 1j * out[1], out[2] + 1j * out[3]


def scatter(rng, rho, wide, end, speeds=(0.,)):
    """Even random scatter over all that light from the start can reach, for a clock at rest at each of the speeds."""
    back = RISE + wide; D = [np.sqrt((1 + v) / (1 - v)) for v in speeds]
    lo_u = min(-back / d for d in D); lo_v = min(-back * d for d in D); far = max((2 * end + back) * max(d, 1 / d) for d in D)
    n = rng.poisson(rho * (far - lo_u) * (far - lo_v) / 2); u, v = rng.uniform(lo_u, far, n), rng.uniform(lo_v, far, n)
    return (u + v) / 2, (v - u) / 2


def seen_by(t, x, speed): g = 1 / np.sqrt(1 - speed ** 2); return g * (t - speed * x), g * (x - speed * t)


def reachable(t, x, wide, end):
    keep = (t > -RISE) & (t < end) & (abs(x) < wide + RISE + t); t, x = t[keep], x[keep]; order = np.argsort(t); return t[order], x[order]


def clock(t, x, wide, speed=0.):
    """A smooth hill in space and time; the arrow turns once per radian of the clock's own time."""
    g = 1 / np.sqrt(1 - speed ** 2); y = x - speed * t
    return np.where((t < 0) & (abs(y) < wide), (1 - (y / wide) ** 2) * -t * (t + RISE), 0) * np.exp(-1j * g * (t - speed * x))


def on_average(cells):
    """Share of the average arrows. Products of two different scatters only, so what is random in each drops out."""
    a, k = (np.array(z) for z in zip(*cells)); both = lambda f: float((abs(f.sum(0)) ** 2 - (abs(f) ** 2).sum(0)).sum())
    return float(np.sqrt(max(both(a - k), 0) / both(a)))


def cells(t, x, all_, kept, wide, wait):
    """The arrows of the last slab, turned back to the clock's phase and added up in small cells."""
    end = t >= wait; box = [np.linspace(wait, wait + BEAT, 7), np.arange(-wide - wait - 12, wide + wait + 13, .75)]; turn = np.exp(1j * t[end])
    add = lambda f: np.histogram2d(t[end], x[end], box, weights=f.real)[0] + 1j * np.histogram2d(t[end], x[end], box, weights=f.imag)[0]
    return add(all_[end] * turn), add(kept[end] * turn)


def share(t, all_, kept, wait):
    end = t >= wait; q = wait / 4
    whole = [float((abs(all_[(t >= k * q) & (t < k * q + min(BEAT, q))]) ** 2).sum()) for k in range(1, 5)]
    return float(np.sqrt((abs(all_ - kept)[end] ** 2).sum() / (abs(all_[end]) ** 2).sum())), whole[3] / whole[0]


def one(rng, rho, half, kind="rest"):
    wide, wait = size(half); gate = wait / 4; end = wait + BEAT
    if kind == "observers":
        t, x = scatter(rng, rho, wide, end, (0., .5)); out = []
        for v in (0., .5):
            a, b = reachable(*seen_by(t, x, v), wide, end); out.append(share(a, *add_up(a, b, clock(a, b, wide), rho, wait, gate), wait)[0])
        return out
    t, x = reachable(*scatter(rng, rho, wide, end), wide, end)
    if kind == "point": i = int(np.argmin(abs(t) + abs(x))); start = np.zeros(len(t), complex); start[i] = 1; return share(t, *add_up(t, x, start, rho, wait, gate), wait)[0]
    speed = .5 if kind == "moving" else 0.; arrows = add_up(t, x, clock(t, x, wide, speed), rho, wait, gate, speed)
    return share(t, *arrows, wait) + ((cells(t, x, *arrows, wide, wait),) if kind == "rest" else ())


def tiles(half, finer=1):
    """The zigzags on square tiles, as on page 4.1.7.5; finer > 1 cuts each step in that many, at the same width and wait."""
    turn = TURN / finer; H = half * finer; N = half * half * finer; q = N // 4; c, s = np.cos(turn), 1j * np.sin(turn)
    j = np.arange(2 * H + 1); h = (j * (2. * H - j)); R, L = h + 0j, h + 0j; kR, kL = R, L; whole = 2 * (h ** 2).sum()
    def go(R, L): a = np.zeros(len(R) + 1, complex); b = a.copy(); a[1:] = c * R + s * L; b[:-1] = c * L + s * R; return a, b
    for n in range(1, N + 1):
        R, L = go(R, L); kR, kL = go(kR, kL)
        if n % q == 0: near = abs(2 * np.arange(len(R)) - n - 2 * H) <= q; kR, kL = kR * near, kL * near
    return float(np.sqrt((abs(R - kR) ** 2 + abs(L - kL) ** 2).sum() / whole))


def wave_check(rng, rho=30, end=12., scatters=400):
    from scipy.special import j0
    bins = np.linspace(0, end, 13); got = [[] for _ in bins[1:]]; off = [[] for _ in bins[1:]]
    for _ in range(scatters):
        n = rng.poisson(rho * end ** 2 * 2); u, v = rng.uniform(0, 2 * end, (2, n)); t, x = (u + v) / 2, (v - u) / 2; k = t < end; t, x = np.r_[0, t[k]], np.r_[0, x[k]]
        o = np.argsort(t); t, x = t[o], x[o]; start = np.zeros(len(t), complex); start[0] = 1; far = add_up(t, x, start, rho, 1e6, 1e6)[0].real; tau = np.sqrt(np.maximum(t * t - x * x, 0))
        for b in range(12):
            m = (tau >= bins[b]) & (tau < bins[b + 1]) & (t > 0); got[b].append(far[m].mean()); off[b].append((far[m] - j0(tau[m]) / 2).sum())
    z = [float(np.mean(o) / (np.std(o, ddof=1) / len(o) ** .5)) for o in off]; return [float(np.mean(g)) for g in got], z


def picture(rho, name):
    """Average length of the arrows in small cells, for one scatter at the long wait."""
    wide, wait = size(8); end = wait + BEAT; t, x = reachable(*scatter(np.random.default_rng(5), rho, wide, end), wide, end)
    a, k = add_up(t, x, clock(t, x, wide), rho, wait, wait / 4); box = [np.arange(-6, end, .9), np.arange(-54, 54.1, .9)]; n = np.histogram2d(t, x, box)[0]
    m = np.sqrt(np.histogram2d(t, x, box, weights=abs(a) ** 2)[0] / np.maximum(n, 1)); early = np.sqrt((abs(a[(abs(t - 4) < 2) & (abs(x) < 3)]) ** 2).mean())
    np.savez_compressed(RUNS / f"arrows_gates_{name}.npz", m=(m / early).astype(np.float32), stray=share(t, a, k, wait)[0])


if __name__ == "__main__":
    what = sys.argv[1]; res = {}; t0 = time.time(); rng = np.random.default_rng(20261227)
    if what == "pictures": picture(8, "loose"); picture(128, "dense")
    if what == "smooth": res = dict(tiles={h: tiles(h) for h in (4, 8, 16, 32)}, finer={h: tiles(h, 8) for h in (4, 8, 16)}, wave=wave_check(rng))
    if what in ("main", "big"):
        for h, r, n in ((4, 2, 60), (4, 8, 60), (4, 32, 40), (4, 128, 12), (8, 2, 40), (8, 8, 40), (8, 32, 24), (16, 2, 24)) if what == "main" else ((8, 128, 3), (16, 8, 4)):
            got = [one(rng, r, h) for _ in range(n)]; res[f"{h},{r}"] = dict(single=[g[0] for g in got], grown=[g[1] for g in got], average=on_average([g[2] for g in got]))
    if what == "extra":
        for k, h, r, n in (("point", 8, 32, 12), ("observers", 8, 32, 12), ("moving", 8, 32, 12)): res[k] = [one(rng, r, h, k) for _ in range(n)]
    if what == "small": res["observers"] = [one(rng, 32, 4, "observers") for _ in range(600)]                                  # the same on a short wait, where many scatters are cheap
    if what == "again": rng = np.random.default_rng(1); res["observers"] = [one(rng, 32, 8, "observers") for _ in range(48)]      # the first 12 were near the mark, so more
    if res: (RUNS / f"gates_{what}.json").write_text(json.dumps(res, indent=1)); print(json.dumps(res)[:6000])
    print("seconds", round(time.time() - t0))
