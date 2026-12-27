"""4.4.29.15 What the law gives the rope, and the coils-on-links picture.

One-time run (decided Dec 1, 2026: numerical checks run once by hand and their results are saved, not run in CI).
Run through tools/run_checks.py. numpy only, about 90 s.
The suspect rope (4.4.29.13) borrowed a second coil, a turn on every link and two stiffness values (8 and 1/4).
Lean_4_4_29_15__RopeFromLaw proves where the first two come from (the gauge principle; the law on quaternions,
which gives two coils with one shared turn and ONE width, so equal stiffness). These checks ask what that leaves:
  C1 links only (the coils-on-links picture taken literally: coils on the links, none at the points): does a tangle hold?
  C2 equal stiffness (what the quaternion law gives): does the held electron keep one size?
  C3 the rope's two stiffness values: does it keep one size from different starts?
  C4 the picture's direction rule (stiff one way, stretchy the other): what happens to colour?
  C5 the picture's shared arms: do the electron's three tangles share strands?
"""
import json
import numpy as np

results, passed, store = {}, [], {}


def check(name, ok, detail):
    passed.append(bool(ok))
    results[name] = {"pass": bool(ok), **detail}
    print(f"{name}: {'PASS' if ok else 'FAIL'}  {detail}")


N, h = 61, 0.5
c = (N - 1) / 2
I, J = np.mgrid[0:N, 0:N]; Xs, Ys = (I - c) * h, (J - c) * h
def ansatz2(cores):
    """cores: ((n1, n2), (px, py)); the field's first guess carries (n1 + n2)/2 turns."""
    psi = np.ones((2, N, N), complex); Ax = np.zeros((N, N)); Ay = np.zeros((N, N))
    for (n1, n2), (px, py) in cores:
        x, y = Xs - px, Ys - py; r = np.hypot(x, y); th = np.arctan2(y, x)
        for a, n in enumerate((n1, n2)):
            psi[a] *= np.tanh(r) ** abs(n) * np.exp(1j * n * th)
        f = (n1 + n2) / 2
        xm, ym = x + h / 2, y; r2 = xm ** 2 + ym ** 2 + 1e-12; Ax += f * (-ym) / r2 * (1 - np.exp(-r2))
        xm, ym = x, y + h / 2; r2 = xm ** 2 + ym ** 2 + 1e-12; Ay += f * xm / r2 * (1 - np.exp(-r2))
    return psi, Ax, Ay


def interp(w, fi, fj):
    i0 = np.clip(np.floor(fi).astype(int), 0, N - 2); j0 = np.clip(np.floor(fj).astype(int), 0, N - 2)
    a = fi - i0; b = fj - j0
    return (1-a)*(1-b)*w[i0, j0] + a*(1-b)*w[i0+1, j0] + (1-a)*b*w[i0, j0+1] + a*b*w[i0+1, j0+1]


def wind(w, i, j, rad=1.2):
    th = np.linspace(0, 2 * np.pi, 97); z = interp(w, i + rad * np.cos(th), j + rad * np.sin(th))
    return int(np.rint(np.sum(np.angle(z[1:] * np.conj(z[:-1]))) / (2 * np.pi)))


def potg(psi,mode,lams):
    if mode=='sep':
        L=np.array(lams)[:,None,None]; return sum(h*h*l/8*((abs(psi[a])**2-1)**2).sum() for a,l in enumerate(lams)), h*h*L/2*(abs(psi)**2-1)*psi
    lam=lams[0]; s=abs(psi[0])**2+abs(psi[1])**2-2
    return h*h*lam/8*(s**2).sum(), h*h*lam/2*s[None]*psi
def energy(psi,Ax,Ay,mode,lams,kx=1.,ky=1.):
    Ux,Uy=np.exp(-1j*h*Ax),np.exp(-1j*h*Ay)
    k=0.5*kx*(abs(psi[:,1:,:]*Ux[None,:-1,:]-psi[:,:-1,:])**2).sum()+0.5*ky*(abs(psi[:,:,1:]*Uy[None,:,:-1]-psi[:,:,:-1])**2).sum()
    B=(Ax[:-1,:-1]+Ay[1:,:-1]-Ax[:-1,1:]-Ay[:-1,:-1])/h
    return float(k+0.5*h*h*(B**2).sum()+potg(psi,mode,lams)[0])
def relax(psi,Ax,Ay,mode,lams,steps,kx=1.,ky=1.,lr=0.1,lrA=0.1,pins=()):
    psi,Ax,Ay=psi.copy(),Ax.copy(),Ay.copy()
    for t in range(steps):
        Ux,Uy=np.exp(-1j*h*Ax)[None],np.exp(-1j*h*Ay)[None]; g=np.zeros_like(psi)
        g[:,:-1,:]+=kx*(psi[:,1:,:]*Ux[:,:-1,:]-psi[:,:-1,:]); g[:,1:,:]+=kx*(psi[:,:-1,:]*np.conj(Ux[:,:-1,:])-psi[:,1:,:])
        g[:,:,:-1]+=ky*(psi[:,:,1:]*Uy[:,:,:-1]-psi[:,:,:-1]); g[:,:,1:]+=ky*(psi[:,:,:-1]*np.conj(Uy[:,:,:-1])-psi[:,:,1:])
        g-=potg(psi,mode,lams)[1]
        gAx,gAy=np.zeros_like(Ax),np.zeros_like(Ay)
        gAx[:-1,:]=-h*kx*np.imag(np.conj(psi[:,:-1,:])*psi[:,1:,:]*Ux[:,:-1,:]).sum(0)
        gAy[:,:-1]=-h*ky*np.imag(np.conj(psi[:,:,:-1])*psi[:,:,1:]*Uy[:,:,:-1]).sum(0)
        B=(Ax[:-1,:-1]+Ay[1:,:-1]-Ax[:-1,1:]-Ay[:-1,:-1])/h
        gAx[:-1,:-1]+=h*B; gAx[:-1,1:]-=h*B; gAy[1:,:-1]+=h*B; gAy[:-1,:-1]-=h*B
        Ax[1:-1,1:-1]-=lrA*gAx[1:-1,1:-1]; Ay[1:-1,1:-1]-=lrA*gAy[1:-1,1:-1]
        psi[:,1:-1,1:-1]+=lr*g[:,1:-1,1:-1]
        for i,j,(n1,n2) in pins:
            if n1: psi[0,i,j]=0
            if n2: psi[1,i,j]=0
    return psi,Ax,Ay
def pinset(cores): return [(int(round(c+px/h)),int(round(c+py/h)),n) for n,(px,py) in cores]
def tri(R=1.8,phi=0.0,q=((1,1),(1,1),(1,1))): return [(q[i],(R*np.cos(phi+2.094395*i),R*np.sin(phi+2.094395*i))) for i in range(3)]
def spread(tg):
    p=np.array([(x,y) for x,y,_ in tg]); 
    return float(np.max(np.linalg.norm(p[:,None]-p[None],axis=-1))) if len(p)>1 else 0.0
def tang(psi,thr=0.75):
    out=[]
    for a in (0,1):
        m=abs(psi[a]); core=m[1:-1,1:-1]
        loc=(core<thr)&(core<=m[2:,1:-1])&(core<=m[:-2,1:-1])&(core<=m[1:-1,2:])&(core<=m[1:-1,:-2])
        for i,j in np.argwhere(loc):
            i+=1;j+=1
            if any(abs(i-p)+abs(j-q)<3 for p,q,_ in out): continue
            q=(wind(psi[0],i,j,2.0),wind(psi[1],i,j,2.0))
            if q!=(0,0): out.append((i,j,q))
    return [((i-c)*h,(j-c)*h,q) for i,j,q in out]


# C1: links only. Each link carries the law's coil (turn theta, width w); the cost is per plaquette, weighted by the
# widths around it, plus a cost for a width away from 1. Seed one whole turn of flux as a tangle-sized lump.
def plaq(tx, ty): return tx[:-1, :-1] + ty[1:, :-1] - tx[:-1, 1:] - ty[:-1, :-1]
def links_only(compact, lam=1.0, steps=6000, lr=0.05):
    r2x = (Xs + h / 2) ** 2 + Ys ** 2 + 1e-12; r2y = Xs ** 2 + (Ys + h / 2) ** 2 + 1e-12
    tx = h * (-Ys) / r2x * (1 - np.exp(-r2x / 1.5 ** 2)); ty = h * Xs / r2y * (1 - np.exp(-r2y / 1.5 ** 2))
    wx = np.ones((N, N)); wy = np.ones((N, N)); rec = []
    rr = np.hypot(Xs[:-1, :-1] + h / 2, Ys[:-1, :-1] + h / 2).ravel(); o = np.argsort(rr)
    for t in range(steps + 1):
        P = plaq(tx, ty); W = wx[:-1, :-1] * wy[1:, :-1] * wx[:-1, 1:] * wy[:-1, :-1]
        f, dP = ((1 - np.cos(P)), W * np.sin(P)) if compact else (P ** 2 / 2, W * P)
        if t % 1500 == 0:
            cum = np.cumsum(P.ravel()[o])
            rec.append(dict(t=t, E=float((W * f).sum() + lam / 8 * h * h * (((wx ** 2 - 1) ** 2).sum() + ((wy ** 2 - 1) ** 2).sum())),
                            flux=float(P.sum() / (2 * np.pi)), r_half=float(rr[o][np.searchsorted(cum, cum[-1] / 2)])))
        gx = np.zeros_like(tx); gy = np.zeros_like(ty)
        gx[:-1, :-1] += dP; gx[:-1, 1:] -= dP; gy[1:, :-1] += dP; gy[:-1, :-1] -= dP
        tx[1:-1, 1:-1] -= lr * gx[1:-1, 1:-1]; ty[1:-1, 1:-1] -= lr * gy[1:-1, 1:-1]
        G = W * f; gwx = np.zeros_like(wx); gwy = np.zeros_like(wy)
        gwx[:-1, :-1] += G / np.maximum(wx[:-1, :-1], 1e-9); gwx[:-1, 1:] += G / np.maximum(wx[:-1, 1:], 1e-9)
        gwy[1:, :-1] += G / np.maximum(wy[1:, :-1], 1e-9); gwy[:-1, :-1] += G / np.maximum(wy[:-1, :-1], 1e-9)
        gwx += lam / 2 * h * h * (wx ** 2 - 1) * wx; gwy += lam / 2 * h * h * (wy ** 2 - 1) * wy
        wx = np.clip(wx - lr * gwx, 0, None); wy = np.clip(wy - lr * gwy, 0, None)
        if t % 1500 == 0: pass
    return rec
L = {"compact (Wilson)": links_only(True), "not compact": links_only(False)}
store["links"] = L
ok = all(r[-1]["r_half"] > 5 * r[0]["r_half"] and r[-1]["E"] < r[0]["E"] / 20 and abs(r[-1]["flux"] - 1) < 1e-3 for r in L.values())
check("C1 links alone can't hold a tangle: the turn's flux spreads to the box", ok,
      {k: {"r_half": [round(x["r_half"], 2) for x in r], "E": [round(x["E"], 4) for x in r]} for k, r in L.items()})


# C2, C3: does the held electron keep one size? Start the three (1,1) tangles close (R = 1.2) and far (R = 3.0).
def settle(mode, lams, R, steps=10000):
    psi, Ax, Ay = ansatz2(tri(R=R))
    for _ in range(steps // 2000): psi, Ax, Ay = relax(psi, Ax, Ay, mode, lams, 2000)
    tg = tang(psi)
    return dict(n=len(tg), counts=[q for *_, q in tg], spread=round(spread(tg), 2)), psi
size = {}
for name, mode, lams in [("rope (8, 1/4)", "sep", [8.0, 0.25]), ("one width, lam 8", "tot", [8.0]), ("one width, lam 2", "tot", [2.0]), ("one width, lam 1/2", "tot", [0.5])]:
    size[name] = {}
    for R in (1.2, 3.0):
        size[name][R], psi = settle(mode, lams, R)
        if name.startswith("rope") and R == 1.2: rope_psi = np.abs(psi)
store["size"] = size
eq_ok = (size["one width, lam 1/2"][1.2]["counts"] == [(3, 3)] and
         abs(size["one width, lam 8"][1.2]["spread"] - size["one width, lam 8"][3.0]["spread"]) > 1.0 and
         abs(size["one width, lam 2"][1.2]["spread"] - size["one width, lam 2"][3.0]["spread"]) > 0.5)
check("C2 with equal stiffness (the quaternion's one width) the electron has no size of its own: it merges or stays where it started",
      eq_ok, {k: {str(R): v for R, v in d.items()} for k, d in size.items() if not k.startswith("rope")})
r = size["rope (8, 1/4)"]
check("C3 with the rope's two stiffness values it returns to one size from both starts",
      r[1.2]["n"] == r[3.0]["n"] == 3 and abs(r[1.2]["spread"] - r[3.0]["spread"]) < 0.2, {str(R): v for R, v in r.items()})
# for (1,1) tangles the one-width cost with lam equals separate costs with 2 lam (both coils have the same width)
psi, Ax, Ay = ansatz2(tri()); same = abs(energy(psi, Ax, Ay, "tot", [1.0]) - energy(psi, Ax, Ay, "sep", [2.0, 2.0]))


# C4: the picture's direction rule: links one way stiff (weight 1.5), the other way stretchy (0.5).
LAMS = [8.0, 0.25]; aniso = {}
for kx, ky in [(1.0, 1.0), (1.5, 0.5)]:
    E = []
    for phi in np.radians([0, 30, 60, 90]):
        cores = tri(phi=phi); psi, Ax, Ay = ansatz2(cores); psi, Ax, Ay = relax(psi, Ax, Ay, "sep", LAMS, 3000, kx, ky, pins=pinset(cores))
        E.append(energy(psi, Ax, Ay, "sep", LAMS, kx, ky))
    Q = []
    for s in range(3):
        q = [(1, 1)] * 3; q[s] = (0, 1); cores = tri(phi=np.pi / 2, q=tuple(q)); psi, Ax, Ay = ansatz2(cores)
        psi, Ax, Ay = relax(psi, Ax, Ay, "sep", LAMS, 3000, kx, ky, pins=pinset(cores)); Q.append(energy(psi, Ax, Ay, "sep", LAMS, kx, ky))
    psi, Ax, Ay = ansatz2([((1, 1), (0.0, 0.0))]); psi, Ax, Ay = relax(psi, Ax, Ay, "sep", LAMS, 3000, kx, ky)
    d = 1 - np.abs(psi[1])
    aniso[f"{kx},{ky}"] = dict(turn_energy=[round(e - min(E), 4) for e in E], quark_slots=[round(e - min(Q), 4) for e in Q],
                               stretchy_core_xy=[float((d[:, int(c)] > 0.25).sum() * h), float((d[int(c), :] > 0.25).sum() * h)])
    if kx != 1.0: store["aniso_psi"] = np.abs(psi[1]).tolist()
store["aniso"] = aniso
a0, a1 = aniso["1.0,1.0"], aniso["1.5,0.5"]
split0 = max(a0["quark_slots"]); split1 = max(a1["quark_slots"])
check("C4 stiff one way and stretchy the other splits the three colour slots 1 + 2 and stretches each tangle",
      split1 > 3 * split0 and sorted(a1["quark_slots"])[1] < 0.02 and a1["stretchy_core_xy"][0] > a1["stretchy_core_xy"][1],
      {"isotropic": a0, "anisotropic": a1})


# C5: shared arms. At the centre of the held electron, how deep is each coil, against one tangle's tail there?
psi, Ax, Ay = ansatz2([((1, 1), (0.0, 0.0))]); psi, Ax, Ay = relax(psi, Ax, Ay, "sep", LAMS, 6000); one = np.abs(psi)
m = rope_psi[0]; core = m[1:-1, 1:-1]
cores = np.argwhere((core < 0.5) & (core <= m[2:, 1:-1]) & (core <= m[:-2, 1:-1]) & (core <= m[1:-1, 2:]) & (core <= m[1:-1, :-2])) + 1
cen = cores.mean(0); R = float(np.linalg.norm(cores - cen, axis=1).mean() * h); ci, cj = int(round(cen[0])), int(round(cen[1]))
tail = lambda a: float(np.interp(R, np.arange(0, 15, h), one[a][int(c):int(c) + 30, int(c)]))
arms = dict(centre_distance=round(R, 2), stretchy_centre=round(float(rope_psi[1][ci, cj]), 3), stretchy_one_tangle_there=round(tail(1), 3),
            stretchy_three_tails_multiplied=round(tail(1) ** 3, 3), stiff_centre=round(float(rope_psi[0][ci, cj]), 3), stiff_one_tangle_there=round(tail(0), 3))
store["rope_psi"] = rope_psi.tolist()
check("C5 the three tangles share their stretchy coil (one dip at the centre) but keep three separate stiff cores",
      arms["stretchy_centre"] < 0.5 * arms["stretchy_three_tails_multiplied"] and arms["stiff_centre"] > 0.95, arms)

results["one_width_equals_equal_stiffness_for_(1,1)"] = {"energy_difference": same}
json.dump(results, open("results.json", "w"), indent=1)
json.dump(store, open("figure_data.json", "w"))
print(f"{sum(passed)}/{len(passed)} passed")
