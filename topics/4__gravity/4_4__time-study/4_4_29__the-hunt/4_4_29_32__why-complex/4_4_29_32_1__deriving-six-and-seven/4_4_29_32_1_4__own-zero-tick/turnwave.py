"""Round 24: can the walls hold themselves? Round 23's box (quarter-turn mirrors at cells 0 and N, its lowest standing
wave inside), but now each cell's turn, counted in quarter turns, is a whole-number value that the strength-1 tick
updates like any other (next = left + right - before), starting at rest. Prints where the mirror cells (odd counts)
are after each tick, and the share of the wave still inside cells 0 to N."""
import numpy as np

TURN = {0: (1, 0), 1: (0, 1), 2: (-1, 0), 3: (0, -1)}


def run(N, T, pad=40):
    M = N + 1 + 2 * pad
    th = np.zeros(M, int); th[pad] = 1; th[pad + N] = 1; thb = th.copy()
    L = np.zeros(M); R = np.zeros(M)
    for i in range(N + 1):
        L[pad + i] = np.sin(np.pi * (i + 0.5) / N) if i < N else 0.0
        R[pad + i] = np.sin(np.pi * (i - 0.5) / N) if i > 0 else 0.0
    tot = (L ** 2 + R ** 2).sum()
    kept, mirrors = [], []
    for _ in range(T):
        a = np.array([TURN[v % 4][0] for v in th], float); b = np.array([TURN[v % 4][1] for v in th], float)
        nL = np.zeros(M); nR = np.zeros(M)
        nL[:-1] = a[1:] * L[1:] - b[1:] * R[1:]
        nR[1:] = b[:-1] * L[:-1] + a[:-1] * R[:-1]
        L, R = nL, nR
        nth = np.zeros(M, int); nth[1:-1] = th[2:] + th[:-2] - thb[1:-1]
        thb, th = th, nth
        kept.append((L[pad:pad + N + 1] ** 2 + R[pad:pad + N + 1] ** 2).sum() / tot)
        mirrors.append(np.flatnonzero(th % 2 == 1) - pad)
    return kept, mirrors


if __name__ == "__main__":
    N = 8
    kept, mirrors = run(N, 20)
    for t in range(20):
        print(f"tick {t + 1:2d}  inside {kept[t]:.2f}  mirror cells {[int(x) for x in mirrors[t]]}")
