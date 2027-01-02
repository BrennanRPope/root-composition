#!/usr/bin/env python3
"""Does an undo from both sides take a value off something else when the product doesn't group? (README, item 6)

Quaternions, octonions and sedenions by doubling (Cayley and Dickson), in exact fractions. The operation is a ∘ b = a + b + a·b and the
undo of a is (1 + a)⁻¹ − 1. Standard library only.
"""
import random
from fractions import Fraction

TRIALS = 40


def conjugate(x):
    return [x[0]] + [-entry for entry in x[1:]]


def product(x, y):
    """(a, b)(c, d) = (a·c − d*·b, d·a + b·c*), down to plain numbers."""
    if len(x) == 1:
        return [x[0] * y[0]]
    half = len(x) // 2
    a, b, c, d = x[:half], x[half:], y[:half], y[half:]
    first = [p - q for p, q in zip(product(a, c), product(conjugate(d), b))]
    second = [p + q for p, q in zip(product(d, a), product(b, conjugate(c)))]
    return first + second


def compose(x, y):
    return [p + q + r for p, q, r in zip(x, y, product(x, y))]


def undo(x):
    slope = [1 + x[0]] + x[1:]
    size = sum(entry * entry for entry in slope)
    turned_over = [entry / size for entry in conjugate(slope)]
    return [turned_over[0] - 1] + turned_over[1:]


def main():
    draw = random.Random(0)
    counts = {}
    for name, size in (("quaternions", 4), ("octonions", 8), ("sedenions", 16)):
        both_sides = taken_off = 0
        for _ in range(TRIALS):
            a, b = ([Fraction(draw.randint(1, 9)) for _ in range(size)] for _ in range(2))
            a_undone, start = undo(a), [0] * size
            both_sides += compose(a, a_undone) == start == compose(a_undone, a)
            taken_off += compose(compose(b, a), a_undone) == b
        counts[name] = (both_sides, taken_off)
        print(f"{name}: of {TRIALS} values a, {both_sides} have an undo from both sides, and it takes a off b ∘ a in {taken_off}")
    assert counts == {"quaternions": (TRIALS, TRIALS), "octonions": (TRIALS, TRIALS), "sedenions": (TRIALS, 0)}
    print("All checks passed.")


if __name__ == "__main__":
    main()
