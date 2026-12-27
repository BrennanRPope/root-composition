"""4.1.7.4: the turns make the tick. Whole numbers and fractions, exact."""
import json, os
from fractions import Fraction as F
from itertools import product
from math import comb
here = os.path.dirname(os.path.abspath(__file__)); results = {}


def check(name, ok, words):
    results[name] = bool(ok); __name__ == "__main__" and print(("PASS  " if ok else "FAIL  ") + name + ": " + words)


def times(a, b): return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]
def plus(a, b): return a[0] + b[0], a[1] + b[1]
def power(a, n):
    out = (F(1), F(0))
    for _ in range(n): out = times(out, a)
    return out
def zigzags(right, left): return ["".join(w) for w in product("RL", repeat=right + left) if w.count("R") == right]
def total(right, left, weight): return sum(comb(right, s) * comb(left, s) * weight ** s for s in range(min(right, left) + 1))     # a weight for each turn back


if __name__ == "__main__":
    small = [(a, b) for a in range(7) for b in range(7)]; w = F(-1, 7)
    # W1: how many zigzags have each number of turns back, and the rule round a little square
    check("W1 zigzags counted by their turns back", all(sum(w ** z.count("RL") for z in zigzags(a, b)) == total(a, b, w) for a, b in small)
          and all(total(a + 1, b + 1, w) - total(a + 1, b, w) - total(a, b + 1, w) + total(a, b, w) == w * total(a, b, w) for a in range(20) for b in range(20)), f"every place up to 6 right and 6 left, and 400 little squares")
    # W2: one turn back: as many as the ticks squared, for every observer who reads whole steps
    readings = [(1, 36), (2, 18), (3, 12), (4, 9), (6, 6), (9, 4)]
    check("W2 the ticks squared count the zigzags that turn back once", all(sum(z.count("RL") == 1 for z in zigzags(a, b)) == a * b for a, b in small) and all(comb(a, 1) * comb(b, 1) == 36 for a, b in readings), "six ticks, read as " + ", ".join(f"{a} and {b}" for a, b in readings))
    # W3: all zigzags together are one mark for each step, and one arrow long
    stay, turn, steps = (F(12, 13), F(0)), (F(0), F(5, 13)), 12; s = (F(0), F(0)); lengths = F(0)
    for z in product((0, 1), repeat=steps): s = plus(s, times(power(turn, sum(z)), power(stay, steps - sum(z)))); lengths += F(12, 13) ** (steps - sum(z)) * F(5, 13) ** sum(z)
    check("W3 all the zigzags come to one arrow", s == power(plus(stay, turn), steps) and s[0] ** 2 + s[1] ** 2 == 1, f"{2 ** steps} zigzags of {steps} steps, whose arrows end to end are {float(lengths):.1f} long")
    # W4: with smaller steps the total goes only by the ticks. Not in Lean
    spread = []
    for finer in (4, 16, 64): here_ = [total(a * finer, b * finer, F(-1, 10 * finer ** 2)) for a, b in ((6, 6), (4, 9), (3, 12), (2, 18))]; spread.append(float(max(here_) - min(here_)))
    check("W4 with smaller steps the total goes by the ticks alone", spread[1] < spread[0] / 3.5 and spread[2] < spread[1] / 3.5 and spread[2] < .003, "four readings of six ticks differ by " + ", ".join(f"{x:.4f}" for x in spread) + " with steps 4, 16 and 64 times finer")
    # W5: a weight for each step and turn, and a weight for each turn back, are one count told two ways
    c, t = F(12, 13), F(5, 13)                                                     # t stands for the size of the turn; two turns make -t*t
    same = True
    for a, b in ((2, 3), (4, 4), (5, 2)):
        by_steps = sum(c ** (a + b + 1 - n) * t ** n * (-1) ** ((n - 1) // 2) for z in zigzags(a, b) for n in [sum(x != y for x, y in zip("L" + z, z + "R"))])
        same &= by_steps == t * c ** (a + b) * total(a, b, -(t / c) ** 2)
    check("W5 weights for steps, or for turns back", same, "coming in from the right side and going out to it")
    print(f"{sum(results.values())} of {len(results)} pass")
    json.dump(results, open(os.path.join(here, "results.json"), "w"), indent=1)
