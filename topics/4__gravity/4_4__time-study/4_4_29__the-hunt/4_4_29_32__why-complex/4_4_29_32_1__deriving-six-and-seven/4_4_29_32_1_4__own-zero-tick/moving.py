"""Round 24: does an enclosure's clock slow when it moves? Round 23's walk with two quarter-turn (mirror) cells that
step one cell to the right every q ticks (speed v = 1/q). A pulse is sent from the left mirror, and the script counts
the ticks for one round trip, divided by the round trip at rest. Two ways for a mirror to step: it simply moves (its
old cell becomes open), or it carries what its cell holds into its new cell (a swap of the two cells). Two box
lengths: the mirrors stay N cells apart (rigid), or round(N / gamma) apart (contracted along the motion). Special
relativity's time dilation is gamma = 1 / sqrt(1 - v^2)."""
import numpy as np


def round_trip(N, q, carry, a0=5):
    M = 6 * N + 40
    L = np.zeros(M); R = np.zeros(M)
    R[a0 + 1] = 1.0
    for t in range(10 * N + 40):
        a = a0 + (t // q if q else 0); b = a + N
        ta = np.ones(M); tb = np.zeros(M)
        ta[[a, b]] = 0.0; tb[[a, b]] = 1.0
        nL = np.zeros(M); nR = np.zeros(M)
        nL[:-1] = ta[1:] * L[1:] - tb[1:] * R[1:]
        nR[1:] = tb[:-1] * L[:-1] + ta[:-1] * R[:-1]
        L, R = nL, nR
        a2 = a0 + ((t + 1) // q if q else 0)
        if carry and a2 != a:
            for w in (a, a + N):
                L[[w, w + 1]] = L[[w + 1, w]]; R[[w, w + 1]] = R[[w + 1, w]]
        if (L ** 2 + R ** 2)[:a2].sum() > 0.5:
            return None  # the pulse is behind the left mirror: it got out
        if t > 2 and abs(R[a2 + 1]) > 0.5:
            return t + 1
    return None


if __name__ == "__main__":
    N = 60
    rest = round_trip(N, 0, False)
    print(f"rest round trip for N = {N}: {rest} ticks")
    for carry in (False, True):
        print("mirror carries its cell when it steps" if carry else "mirror just steps")
        print("   v      gamma   gamma^2   rigid/rest   contracted N'   contracted/rest")
        for q in (10, 5, 4, 3, 2):
            v = 1 / q
            g = 1 / np.sqrt(1 - v * v)
            rig = round_trip(N, q, carry)
            Nc = int(round(N / g))
            con = round_trip(Nc, q, carry)
            f = lambda x: "leaks" if x is None else f"{x / rest:.4f}"
            print(f"{v:6.3f}  {g:7.4f}  {g * g:7.4f}   {f(rig):>9s}      {Nc:5d}          {f(con):>9s}")
