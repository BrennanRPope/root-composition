"""Later less earlier, on single scatters: does a clock go straight? Later hops less earlier ones (second test of 4.1.7.6).
Run by hand: python3 table.py main (needs gcc and numpy; minutes; dense 3 takes about twenty). Writes runs/table_<name>.json."""
import ctypes, json, pathlib, subprocess, sys, tempfile, time
import numpy as np
from numpy.ctypeslib import ndpointer
from gates import size, clock, BEAT, RISE
HERE = pathlib.Path(__file__).resolve().parent; RUNS = HERE / "runs"
_SO = pathlib.Path(tempfile.gettempdir()) / "table_4_1_7_6.so"                       # built from table.c beside this file
if not _SO.exists(): subprocess.run(["gcc", "-O3", "-march=native", "-ffast-math", "-fopenmp", "-shared", "-fPIC", "-o", str(_SO), str(HERE / "table.c"), "-lm"], check=True)
lib = ctypes.CDLL(str(_SO))
F, I = ndpointer(np.float32, flags="C"), ndpointer(np.int32, flags="C")
lib.later_less_earlier.argtypes = [ctypes.c_int, ctypes.c_int, I, ctypes.c_float, ctypes.c_float, F, F]
WIDE = 1.5                                                                    # width of one small detector; it is 2 long in time


def centres(half): wide, wait = size(half); n = int((wide + wait / 2) / WIDE); return WIDE * np.arange(-n, n + 1)


def questions(t, x, half, share):
    """Columns: the start, a start at one event, then four rows of small detectors. share: spacetime for each event."""
    wide, wait = size(half); V = [np.where(t > -RISE, clock(t, x, wide), 0) * share, np.zeros(len(t), complex)]; V[1][np.argmin(abs(t) + abs(x))] = 1
    for k in range(1, 5):
        s = t - k * wait / 4; hill = np.where(abs(s) < 1, np.cos(np.pi * s / 2) ** 2, 0) * np.exp(-1j * t) * share
        V += [hill * (abs(x - c) < WIDE / 2) for c in centres(half)]
    return np.array(V).T


def table(t, x, rho, V, terms=250):
    """The method's table between the columns of V, W = (iD + |iD|) / 2, and the start's arrows at every event."""
    u, v = t - x, t + x; o = np.argsort(u); n = len(o); rank = np.empty(n, np.int32); rank[np.argsort(v[o])] = np.arange(1, n + 1)
    def D(A): out = np.zeros_like(A); lib.later_less_earlier(n, A.shape[1], rank, .5, -1 / rho, A, out); return -out
    p = np.random.default_rng(0).normal(size=(n, 4)).astype(np.float32)
    for _ in range(40): q = -D(D(p)); top = float(np.sqrt((q ** 2).sum(0) / (p ** 2).sum(0)).max()); p = q / np.sqrt((q ** 2).sum(0))
    top = 1.03 * top ** .5; m = V.shape[1]; A = np.ascontiguousarray(np.hstack([V.real, V.imag])[o], np.float32)
    M = lambda B: (-2 / top ** 2) * D(D(B)) - B                               # |z| = 2/pi (1 + 2 sum (-1)^(k+1) T_2k(z) / (4k^2 - 1))
    now, last = M(A), A; S = A * np.float32(.5) + now * np.float32(1 / 3)
    for k in range(2, terms): now, last = 2 * M(now) - last, now; S += np.float32((-1) ** (k + 1) / (4 * k * k - 1)) * now
    S *= np.float32(4 * top / np.pi); DA = D(A); SV, DV = S[:, :m] + 1j * S[:, m:], DA[:, :m] + 1j * DA[:, m:]
    WV = (1j * DV + SV) / 2; back = np.empty(n, int); back[o] = np.arange(n); return V.conj().T @ WV[back], WV[back][:, 0], top


def smooth(half):
    """The same table from the known wave: one arrow e^(-iwt + ikx) for each k, weight dk / (4 pi w)."""
    wide, wait = size(half); k = np.linspace(-12, 12, 24001); w = np.sqrt(1 + k * k); tt = np.linspace(-1, 1, 401); g = np.cos(np.pi * tt / 2) ** 2
    row = np.trapezoid(g[:, None] * np.exp(1j * (w - 1) * tt[:, None]), tt, axis=0); cell = WIDE * np.sinc(k * WIDE / 2 / np.pi)
    ts = np.linspace(-RISE, 0, 801); xs = np.linspace(-wide, wide, 1601); a = np.trapezoid((-ts * (ts + RISE))[:, None] * np.exp(1j * (w - 1) * ts[:, None]), ts, axis=0)
    b = np.array([np.trapezoid((1 - (xs / wide) ** 2) * np.cos(q * xs), xs) for q in k]); V = [a * b, np.ones(len(k), complex)]
    for r in range(1, 5): T = r * wait / 4; V += [row * cell * np.exp(1j * (w - 1) * T - 1j * k * c) for c in centres(half)]
    V = np.array(V).T; return V.conj().T @ (V * ((k[1] - k[0]) / (4 * np.pi * w))[:, None])


def answers(G, half):
    """Odds of the string of questions, from the table alone."""
    wide, wait = size(half); c = centres(half); n = len(c); val, vec = np.linalg.eigh((G + G.conj().T) / 2); E = np.sqrt(np.maximum(val, 0))[:, None] * vec.conj().T
    def project(cols, z): U, s, _ = np.linalg.svd(E[:, cols], full_matrices=False); U = U[:, s > 1e-3 * s[0]]; return U @ (U.conj().T @ z)
    out = {}
    for name, col in (("wide", 0), ("point", 1)):
        z = E[:, col] / np.linalg.norm(E[:, col]); rows = [2 + n * r + np.arange(n) for r in range(4)]; near = [r[abs(c) <= wait / 4] for r in rows]
        found = [float(np.linalg.norm(project(r, z)) ** 2) for r in rows]; y = z; passed = []
        for r in near: y = project(r, y); passed.append(float(np.linalg.norm(y) ** 2))
        end = project(rows[3], z); out[name] = dict(found=found, passed=passed, stray=float(np.linalg.norm(end - y) / np.linalg.norm(end)), outside=float(np.linalg.norm(end - project(near[3], end)) / np.linalg.norm(end)))
    return out


def exact(rng, rho, half):
    """The same strays with the positive part taken from all the eigenvalues, beside the quick way. Small scatters only."""
    wide, wait = size(half); far = wait + wide + 20; n = rng.poisson(rho * 4 * far * far); t, x = rng.uniform(-far, far, n), rng.uniform(-far, far, n); k = region(t, x, half, "snug"); t, x = t[k], x[k]; V = questions(t, x, half, 1 / rho)
    C = (t[:, None] - t[None] > abs(x[:, None] - x[None])).astype(float); R = np.linalg.solve(np.eye(len(t)) + C / (2 * rho), C / 2); val, vec = np.linalg.eigh(-1j * (R - R.T)); E = np.sqrt(np.maximum(val, 0))[:, None] * (vec.conj().T @ V)
    return dict(events=len(t), quick=answers(table(t, x, rho, V)[0], half)["wide"]["stray"], exact=answers(E.conj().T @ E, half)["wide"]["stray"])


def region(t, x, half, kind):
    wide, wait = size(half); X = wide + wait / 2 + 2; lo, hi = -RISE - 1, wait + 3
    if kind == "larger": return (t > lo - 8) & (t < hi + 8) & (abs(x) < X + 8)
    if kind == "later": return (t > lo) & (t < hi + 8) & (abs(x) < X)
    if kind == "diamond": mid = (lo + hi) / 2; return abs(x) + abs(t - mid) < (hi - lo) / 2 + X - 2
    return (t > lo) & (t < hi) & (abs(x) < X)


def one(rng, rho, half, kinds=("snug",), terms=250, picture=None):
    wide, wait = size(half); far = wait + 3 + 8 + wide + wait / 2 + 12; n = rng.poisson(rho * 4 * far * far); t, x = rng.uniform(-far, far, n), rng.uniform(-far, far, n); out = {}
    for kind in kinds:
        k = region(t, x, half, kind); a, b = t[k], x[k]; G, psi, top = table(a, b, rho, questions(a, b, half, 1 / rho), terms); r = answers(G, half)
        slab = [float((abs(psi[abs(a - q * wait / 4) < min(BEAT, wait / 4) / 2]) ** 2).sum()) / rho for q in range(1, 5)]; r["length"] = [s / slab[0] for s in slab]; r["events"] = int(k.sum())
        if picture: box = [np.arange(-7, wait + 3, .9), np.arange(-33.3, 33.4, .9)]; m = np.histogram2d(a, b, box)[0]; np.savez(picture, m=np.sqrt(np.histogram2d(a, b, box, weights=abs(psi) ** 2)[0] / np.maximum(m, 1)))
        r["square"] = float(G[0, 0].real); out[kind] = r
    return out


if __name__ == "__main__":
    what = sys.argv[1]; t0 = time.time(); rng = np.random.default_rng(20261227); res = {}
    if what == "smooth":
        for h in (4, 8): res[h] = dict(answers(smooth(h), h), square=float(smooth(h)[0, 0].real)); print(h, res[h])
    if what == "try":
        for terms in (60, 250): t1 = time.time(); r = one(np.random.default_rng(3), 8, 4, terms=terms)["snug"]; print(terms, r, round(time.time() - t1, 1))
        t1 = time.time(); print(one(np.random.default_rng(3), 8, 8, terms=20)["snug"]["events"], "20 terms", round(time.time() - t1, 1))
    if what == "main":
        for h, r, n in ((4, 2, 8), (4, 8, 8), (4, 32, 6), (8, 2, 6), (8, 8, 4)): res[f"{h},{r}"] = [one(rng, r, h)["snug"] for _ in range(n)]
    if what == "dense": 
        res["8,32"] = []
        for i in range(int(sys.argv[2])): res["8,32"].append(one(np.random.default_rng(90 + i), 32, 8, picture=RUNS / "arrows_table_dense.npz" if i == 0 else None)["snug"]); (RUNS / "table_dense.json").write_text(json.dumps(res, indent=1))
    if what == "loose": res["8,8"] = [one(np.random.default_rng(90), 8, 8, picture=RUNS / "arrows_table_loose.npz")["snug"]]
    if what == "exact": res["4,2"] = [exact(rng, 2, 4) for _ in range(4)]; print(res)
    if what == "edge":
        for h, r, n in ((4, 8, 8), (4, 32, 2), (8, 8, 2)): res[f"{h},{r}"] = [one(rng, r, h, ("snug", "larger", "diamond", "later")) for _ in range(n)]
    if what != "try": (RUNS / f"table_{what}.json").write_text(json.dumps(res, indent=1))
    print("seconds", round(time.time() - t0))
