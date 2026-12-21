"""Round 79: giving walls energy, run as fixed in the README before computing. Cells on a line with the neighbour pull
(strength one half per unit link); a mirror wall at a fractional position x, whose link to the last cell of a box has
length l and pull one half over l; the wall, with inertia M put in by hand, feels the change in that link's stored
energy as it moves. Sub-steps of one twentieth of a tick (velocity Verlet). W1: one box, a free wall with nothing
beyond. W2: two boxes sharing a free wall between fixed walls."""
import math
import numpy as np

C2 = 0.5
DT = 0.05
LO, HI = 0.1, 1.1     # a box's last link is kept between these lengths; a cell joins or leaves outside them


class Line:
    def __init__(self, L, x, left_on=True, right_on=True):
        self.L = L; self.x = x
        self.u = np.zeros(L + 1); self.p = np.zeros(L + 1)
        self.nL = math.ceil(x) - 1 if left_on else 0          # left box: cells 1..nL
        self.mR = math.floor(x) + 1 if right_on else L        # right box: cells mR..L-1
        self.left_on, self.right_on = left_on, right_on

    def lL(self): return self.x - self.nL
    def lR(self): return self.mR - self.x

    def potential_and_forces(self):
        u = self.u; F = np.zeros_like(u); V = 0.0; fw = 0.0
        if self.left_on and self.nL >= 1:
            a = np.concatenate(([0.0], u[1:self.nL + 1]))         # fixed wall at 0
            d = np.diff(a); V += C2 / 2 * (d @ d)
            F[1:self.nL + 1] += C2 * (np.concatenate((d, [0.0]))[1:] - d)   # -dV/du_i over internal links
            l = self.lL(); V += C2 / 2 * u[self.nL] ** 2 / l
            F[self.nL] -= C2 * u[self.nL] / l
            fw += C2 / 2 * u[self.nL] ** 2 / l ** 2               # pushes the wall to larger x
        if self.right_on and self.mR <= self.L - 1:
            a = np.concatenate((u[self.mR:self.L], [0.0]))        # fixed wall at L
            d = np.diff(a); V += C2 / 2 * (d @ d)
            F[self.mR:self.L] += C2 * (d - np.concatenate(([0.0], d))[:-1])
            l = self.lR(); V += C2 / 2 * u[self.mR] ** 2 / l
            F[self.mR] -= C2 * u[self.mR] / l
            fw -= C2 / 2 * u[self.mR] ** 2 / l ** 2
        return V, F, fw

    def regrid(self):
        if self.left_on:
            l = self.lL()
            if l >= HI:          # a cell joins the left box with the value that keeps the link's energy
                n = self.nL + 1; self.u[n] = self.u[self.nL] * (l - 1) / l; self.p[n] = self.p[self.nL] * (l - 1) / l
                self.nL = n
            elif l < LO:
                self.u[self.nL] = 0; self.p[self.nL] = 0; self.nL -= 1
        if self.right_on:
            l = self.lR()
            if l >= HI:
                m = self.mR - 1; self.u[m] = self.u[self.mR] * (l - 1) / l; self.p[m] = self.p[self.mR] * (l - 1) / l
                self.mR = m
            elif l < LO:
                self.u[self.mR] = 0; self.p[self.mR] = 0; self.mR += 1


def box_modes(n, l):
    K = np.diag(np.full(n, 2.0)) - np.diag(np.ones(n - 1), 1) - np.diag(np.ones(n - 1), -1)
    K[-1, -1] = 1 + 1 / l
    w2, vec = np.linalg.eigh(C2 * K)
    return np.sqrt(w2), vec


def actions(u, p, w, vec):
    q, pq = vec.T @ u, vec.T @ p
    return (pq ** 2 + w ** 2 * q ** 2) / (2 * w)


def run(line, M, P, stop, steps_max, every=200):
    V, F, fw = line.potential_and_forces()
    rows = []
    for s in range(steps_max):
        line.p += DT / 2 * F; P += DT / 2 * fw
        line.u += DT * line.p; line.x += DT * P / M
        line.regrid()
        V, F, fw = line.potential_and_forces()
        line.p += DT / 2 * F; P += DT / 2 * fw
        if s % every == 0 or stop(line):
            K = 0.5 * (line.p @ line.p)
            rows.append((s * DT, line.x, V + K, P * P / (2 * M)))
            if stop(line):
                break
    return rows, P


def main():
    global w1_rows, E0, w2_runs
    # W1
    line = Line(200, 40.0, left_on=True, right_on=False)
    w, vec = box_modes(line.nL, line.lL())
    line.u[1:line.nL + 1] = vec[:, 0]
    E0 = 0.5 * w[0] ** 2
    M = 10000 * E0
    rows, P = run(line, M, 0.0, lambda l: l.x >= 60, 10 ** 7)
    t, x, Ef, Kw = rows[-1]
    w, vec = box_modes(line.nL, line.lL())
    J = actions(line.u[1:line.nL + 1], line.p[1:line.nL + 1], w, vec)
    tot_dev = max(abs((r[2] + r[3]) / E0 - 1) for r in rows)
    Ex_dev = abs(Ef * x / (E0 * 40) - 1)
    share = J[0] / J.sum()
    print("== W1: one box, a free wall, inertia 10 000 times the pattern's energy ==")
    print("  the wall went from 40 to %.2f in %.0f ticks, ending at speed %.4f cells per tick (wave speed %.3f)"
          % (x, t, P / M, math.sqrt(C2)))
    print("  field energy %.5f of the start, wall's energy %.5f of the start; total kept within %.3f%%"
          % (Ef / E0, Kw / E0, 100 * tot_dev))
    print("  field energy x width %.5f of the start (within %.2f%%); lowest pattern's share of the count %.5f"
          % (Ef * x / (E0 * 40), 100 * Ex_dev, share))
    print("  -> %s" % ("passes" if tot_dev <= 0.005 and Ex_dev <= 0.02 and share >= 0.98 else "FAILS"))
    w1_rows = rows

    # W2
    print("\n== W2: two boxes sharing a free wall, fixed walls 121 cells apart ==")
    w2_runs = {}
    for (Ja, Jb), x0 in (((1, 1), 50.0), ((4, 1), 70.0), ((4, 1), 78.0)):
        L = 121
        line = Line(L, x0)
        wa, va = box_modes(line.nL, line.lL()); wb, vb = box_modes(L - line.mR, line.lR())
        # each box in its lowest pattern with count J: amplitude^2 = 2 J / w
        line.u[1:line.nL + 1] = va[:, 0] * math.sqrt(2 * Ja / wa[0])
        line.u[line.mR:L] = vb[::-1, 0] * math.sqrt(2 * Jb / wb[0])
        E = Ja * wa[0] + Jb * wb[0]
        M = 1000 * E
        rows, P = run(line, M, 0.0, lambda l: False, 400000, every=100)
        xs = np.array([r[1] for r in rows]); ts = np.array([r[0] for r in rows])
        # balance: least total J_a w(a) + J_b w(L - a) with the smooth rate w = pi sqrt(C2) / width
        bal = L * math.sqrt(Ja) / (math.sqrt(Ja) + math.sqrt(Jb))
        tot = np.array([r[2] + r[3] for r in rows])
        # average over whole swings: from the first to the last time the wall crosses its mean going up
        mean0 = xs.mean(); up = np.where((xs[:-1] < mean0) & (xs[1:] >= mean0))[0]
        avg = xs[up[0]:up[-1]].mean() if len(up) >= 2 else xs.mean()
        w2_runs[(Ja, Jb, x0)] = (ts, xs, bal)
        print("  counts %d and %d, released at %.0f: balance %.2f; time-averaged wall %.2f over %d whole swings "
              "(off by %.2f cells); swing from %.1f to %.1f; total energy kept within %.3f%% -> %s"
              % (Ja, Jb, x0, bal, avg, max(len(up) - 1, 0), avg - bal, xs.min(), xs.max(),
                 100 * np.abs(tot / tot[0] - 1).max(), ("passes" if abs(avg - bal) <= 1 else "FAILS") if x0 != 78.0
                 else "information, not a test: a smaller swing, released nearer the balance"))


if __name__ == "__main__":
    main()
