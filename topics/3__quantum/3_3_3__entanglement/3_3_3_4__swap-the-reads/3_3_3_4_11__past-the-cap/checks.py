"""3.3.3.4.11: the two halves of the score, what the near end sees when asked twice, and where the order shows."""
import json, os, random
from fractions import Fraction as F
from itertools import product
from mirrors import *
rng = random.Random(11); at = os.path.dirname(os.path.abspath(__file__)); n_pass = total = 0
def check(name, ok, info=""):
    global n_pass, total
    total += 1; n_pass += bool(ok); print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)
good, past, dots, n = True, 0, [], 0
while n < 1200:
    d = rng.randint(1, 4); h, (R, S) = whole(random_mirror(rng, d), random_mirror(rng, d)); L = [leaning(rng, h, R, S, e, d) for e in (1, -1)]
    if not all(L): continue
    s = [half(h, R, S, l, e) for l, e in zip(L, (1, -1))]; c = [alike(h, R, S, l) for l in L]; n += 1
    good &= s[0] ** 2 <= 2 + 2 * c[0] and s[1] ** 2 <= 2 - 2 * c[1]; over = s[0] ** 2 + s[1] ** 2 > 4; good &= not over or c[0] != c[1]; past += over
    dots.append([float(s[0]), float(s[1]), c[0] == c[1]])
check("P1 any far end at all: each half obeys its bound, and past 2² the near table follows the far question", good and past > 50, f"{n} cases, {past} past it")
same, best = True, F(0)
for _ in range(300):
    d, f = rng.randint(2, 3), rng.randint(2, 3); h, (R, S) = whole(random_mirror(rng, d), random_mirror(rng, d)); k, (B, C) = whole(random_mirror(rng, f), random_mirror(rng, f))
    t = [[rng.randint(-3, 3) for _ in range(f)] for _ in range(d)]
    if not any(map(any, t)): continue
    waiting = [(1, list(col)) for col in zip(*t)]; L = [from_a_tie(k, Q, t) for Q in (B, C)]
    same &= shares(in_a_row(h, R, S, waiting)) == shares(in_a_row(h, R, S, L[0])) == shares(in_a_row(h, R, S, L[1])); s = [half(h, R, S, l, e) for l, e in zip(L, (1, -1))]; same &= s[0] ** 2 + s[1] ** 2 <= 4; best = max(best, sum(s))
check("P2 a quantum far end hides the order: one near table, whether it is written last or first with either question", same, "300 random ties")
Z, X = [[1, 0], [0, -1]], [[0, 1], [1, 0]]; even = [[1, 0], [0, 1]]; P, Q = [[119, 120], [120, -119]], [[119, -120], [-120, -119]]
s = [half(1, Z, X, from_a_tie(169, B, even), e) for B, e in ((P, 1), (Q, -1))]
check("P3 the arrows (12, 5) score 478/169 this way, just under the cap", sum(s) == F(478, 169) and s[0] ** 2 + s[1] ** 2 < 4, f"halves {s[0]} and {s[1]}")
R, S = [[4, 3], [3, -4]], [[4, -3], [-3, -4]]; L = [[(1, [1, 0]), (-1, [0, 1])], [(1, [1, 1]), (-1, [1, -1])]]; s = [half(5, R, S, l, e) for l, e in zip(L, (1, -1))]
check("P4 the bound is met exactly: halves 8/5 and 6/5, with one near table", s == [F(8, 5), F(6, 5)] and shares(in_a_row(5, R, S, L[0])) == shares(in_a_row(5, R, S, L[1])))
R, S = [[int(i == j) * a for j in range(4)] for i, a in enumerate((1, -1, 1, -1))], [[int(i == j) * a for j in range(4)] for i, a in enumerate((1, -1, -1, 1))]
L = [[(1, [1, 0, 0, 0]), (-1, [0, 1, 0, 0])], [(1, [0, 0, 1, 0]), (-1, [0, 0, 0, 1])]]; s = [half(1, R, S, l, e) for l, e in zip(L, (1, -1))]
check("P5 a far question that changes which kind of arrow arrives scores 4; one near question can't tell, two in a row can", sum(s) == 4 and all(len({F(once(1, M, l)[0], sum(once(1, M, l))) for l in L}) == 1 for M in (R, S)) and alike(1, R, S, L[0]) == 1 and alike(1, R, S, L[1]) == -1)
flat = True
for a, b, c, d in product(range(-4, 5), repeat=4):
    A, B = [[a, b], [b, -a]], [[c, d], [d, -c]]; M = [[x + y for x, y in zip(p, q)] for p, q in zip(times(A, B), times(B, A))]; flat &= M[0][1] == M[1][0] == 0 and M[0][0] == M[1][1]
check("P6 for balanced mirrors on two-valued strands the near table can't follow the far question at all: there the cap is quantum theory's alone", flat, "6561 pairs of mirrors")
print(f"\n{n_pass}/{total} pass")
json.dump({"cases": n, "past": past, "dots": [[round(x, 4), round(y, 4), z] for x, y, z in dots]}, open(os.path.join(at, "results.json"), "w"))
raise SystemExit(n_pass != total)
