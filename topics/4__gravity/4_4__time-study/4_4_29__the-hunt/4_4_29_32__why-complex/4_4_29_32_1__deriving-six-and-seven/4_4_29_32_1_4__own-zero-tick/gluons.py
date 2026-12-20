"""Round 30: how many independent small turns (generators) do the theory's pieces give a triplet? Each generator is a
3 x 3 matrix with whole Gaussian-integer entries, i times a Hermitian matrix. The script closes each set under
commutators ([A, B] = AB - BA, the small turn that two small turns leave when done in opposite orders) and counts the
independent ones, exactly, with whole numbers and fractions. Colour's group SU(3) has 8 (one per gluon); turns of
space have 3."""
from fractions import Fraction
import itertools

N = 3


def mat(rows):
    return tuple(tuple(complex(x) for x in r) for r in rows)


def mul(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(N)) for j in range(N)) for i in range(N))


def comm(A, B):
    AB, BA = mul(A, B), mul(B, A)
    return tuple(tuple(AB[i][j] - BA[i][j] for j in range(N)) for i in range(N))


def vec(A):
    return [Fraction(int(round(z.real))) for r in A for z in r] + [Fraction(int(round(z.imag))) for r in A for z in r]


def rank(vs):
    rows = [list(v) for v in vs]
    r, cols = 0, len(rows[0]) if rows else 0
    for c in range(cols):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c] / rows[r][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def closure(gens):
    basis = []
    def add(A):
        if rank([vec(B) for B in basis] + [vec(A)]) > len(basis):
            basis.append(A)
            return True
        return False
    for g in gens:
        add(g)
    grew = True
    while grew:
        grew = False
        for A, B in itertools.combinations(list(basis), 2):
            if add(comm(A, B)):
                grew = True
    return len(basis)


I = 1j
P = [[0, 0, 1], [1, 0, 0], [0, 1, 0]]              # the threefold turn: member 1 -> 2 -> 3 -> 1
PT = [[0, 1, 0], [0, 0, 1], [1, 0, 0]]
hop_real = mat([[I * (P[i][j] + PT[i][j]) for j in range(3)] for i in range(3)])   # hop around the triangle
hop_turn = mat([[P[i][j] - PT[i][j] for j in range(3)] for i in range(3)])         # hop with a quarter-turn phase
tick_diff = mat([[I, 0, 0], [0, -I, 0], [0, 0, 0]])                                 # members tick at different rates
tick_diff2 = mat([[I, 0, 0], [0, I, 0], [0, 0, -2 * I]])
space = [mat([[0, 0, 0], [0, 0, -1], [0, 1, 0]]), mat([[0, 0, 1], [0, 0, 0], [-1, 0, 0]]),
         mat([[0, -1, 0], [1, 0, 0], [0, 0, 0]])]                                    # turns of space

if __name__ == "__main__":
    cases = [
        ("turns of space on a real triplet", space),
        ("different ticks only (phases)", [tick_diff, tick_diff2]),
        ("hops around the triangle, both kinds", [hop_real, hop_turn]),
        ("hops plus one tick difference", [hop_real, hop_turn, tick_diff]),
        ("one real hop plus one tick difference", [hop_real, tick_diff]),
        ("turns of space plus one tick difference", space + [tick_diff]),
    ]
    for name, gens in cases:
        print(f"{name:42s} {closure(gens)} independent generators")
