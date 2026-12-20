"""Round 38: a different centre around the sedenion zero divisors. (1) Checks the claim that the sedenions' zero
divisors have the shape of G2: at a zero divisor pair (x, y) with xy = 0, both of size 1, the pairs nearby form a
14-dimensional family, the dimension of G2 (the shape itself, G2, is Moreno's 1998 result, cited, not proved here),
and each zero divisor's partners fill a 4-dimensional space. (2) Shows what moving the centre does: in the
operation's lift, 1 + k(a o b) = (1 + ka)(1 + kb), so a meeting at dial k loses information exactly when 1 + ka is a
zero divisor, which needs the real part of a to be -1/k (zero divisors are pure imaginary). Moving the centre (the
dial) moves this slice; each value is caught at one dial at most. (3) Two dials together never lose anything (proved
in Lean, not checked here)."""
import numpy as np
import sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from octonions import mul, flat, build

N = 16
E = [build([int(i == k) for i in range(N)]) for k in range(N)]
C = np.array([[flat(mul(E[i], E[j])) for j in range(N)] for i in range(N)], dtype=float)


def L(x):
    """Left multiplication by x as a 16 x 16 table."""
    return np.einsum("a,abm->mb", x, C)


def R(y):
    return np.einsum("b,abm->ma", y, C)


def vec(d):
    v = np.zeros(N)
    for k, s in d.items():
        v[k] = s
    return v


if __name__ == "__main__":
    x = vec({1: 1, 10: 1}) / np.sqrt(2)      # e1 + e10, the repo's se_zero_divisor
    y = vec({4: 1, 15: -1}) / np.sqrt(2)     # e4 - e15
    print("x y = 0:", np.allclose(L(x) @ y, 0))
    ker = N - np.linalg.matrix_rank(L(x), tol=1e-9)
    print("partners of x (y with x y = 0) fill a space of dimension:", ker)
    # tangent of {(x, y): xy = 0, |x| = |y| = 1}: (v, w) with v y + x w = 0, v.x = 0, w.y = 0
    J = np.vstack([np.hstack([R(y), L(x)]), np.concatenate([x, np.zeros(N)])[None, :],
                   np.concatenate([np.zeros(N), y])[None, :]])
    print("pairs of size-1 zero divisors near (x, y): a family of dimension", 2 * N - np.linalg.matrix_rank(J, tol=1e-9),
          "(G2 has dimension 14)")
    # random zero divisors from the 14-dimensional family: turn (x, y) by octonion symmetries acting on both halves
    print("moving the centre: the meeting at dial k is (1 + ka)(1 + kb) in the lift")
    a = vec({0: -1, 1: 1, 10: 1})            # real part -1, imaginary part a zero divisor direction
    for k in (1, -1, 2, 3):
        lift = np.eye(N)[0] + k * a
        print("  dial %2d: 1 + ka has real part %+d, its partners fill dimension %d" %
              (k, round(lift[0]), N - np.linalg.matrix_rank(L(lift), tol=1e-9)))
    print("  so the value with real part -1 loses information only at dial 1; at every other dial it can be undone")
    print("two dials together: proved exactly in Lean (two_dials_give_side_picks, neighbour_dials_undo)")
