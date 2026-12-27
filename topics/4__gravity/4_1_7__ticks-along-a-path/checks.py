"""4.1.7: the ticks along a path, a straight run. Everything here is exact: whole numbers and fractions."""
import json, os
from fractions import Fraction as F
from itertools import product
here = os.path.dirname(os.path.abspath(__file__)); results = {}


def check(name, ok, words):
    results[name] = bool(ok); __name__ == "__main__" and print(("PASS  " if ok else "FAIL  ") + name + ": " + words)


# light speed 1; a step is (time, place), its light readings are time + place and time - place
runs = [(t, x, n) for t in range(1, 101) for x in range(-t + 1, t) for n in range(1, t + 1) if t * t - x * x == n * n]
frames = [((D + 1 / D) / 2, (D - 1 / D) / 2) for D in {F(a, b) for a, b in product(range(1, 8), repeat=2)}]


def seen_by(step, frame): return step[0] * frame[0] + step[1] * frame[1], step[0] * frame[1] + step[1] * frame[0]


# T1: whatever observer looks, a run of n ticks has light readings that multiply to n*n, and one observer sees it wait for a time n
kept = all((s := seen_by((t, x), f))[0] > 0 and s[0] ** 2 - s[1] ** 2 == n * n for t, x, n in runs for f in frames)
waits = all(seen_by((n, 0), (F(t, n), F(x, n))) == (t, x) for t, x, n in runs)
check("T1 every run of whole ticks is a wait, seen by someone else", kept and waits, f"{len(runs)} straight runs that take up to 100 units of time, each told to {len(frames)} observers")

# T2: a clock that moved counts less than one that stayed, and the same for both directions
moved = [(t, n) for t, x, n in runs if x]
check("T2 a clock that moved counts less", all(n < t for t, n in moved) and all(n == t for t, x, n in runs if not x), f"in all {len(moved)} runs that move; the first is {min(moved)[1]} ticks in {min(moved)[0]} units of time")


# T3: each assumption is needed
def turned(a, b): return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]
def times(turn, n):
    out = (F(1), F(0))
    for _ in range(n): out = turned(out, turn)
    return out
own_time, readings = (lambda step: step[0]), (lambda step: step[0] ** 2 - step[1] ** 2)
def same_for_all(mark): return all(mark(seen_by((t, x), f)) == mark((t, x)) for t, x, n in runs for f in frames)
def adds_at_rest(mark): return mark((0, 0)) == 0 and all(mark((n + 1, 0)) == mark((n, 0)) + mark((1, 0)) for n in range(50))
def one_mark_each(mark): return all(mark((t, x)) == n * mark((1, 0)) for t, x, n in runs)
time_differs = own_time(seen_by((F(1), F(0)), (F(5, 4), F(3, 4))))
time_fails = adds_at_rest(own_time) and not same_for_all(own_time) and not one_mark_each(own_time)
square_fails = same_for_all(readings) and not adds_at_rest(readings) and not one_mark_each(readings)
left, right = (F(0), F(1)), (F(0), F(-1)); agree = all(times(left, 2 * n) == times(right, 2 * n) for n in range(50))
check("T3 each assumption is needed", time_fails and square_fails and agree and left != right,
      f"an observer's own time adds, and one tick of mine takes {time_differs} for someone at three fifths of light speed; the square of the ticks looks the same to all, and two ticks give {readings((2, 0))}; for turns, a quarter turn left or right for half a tick agree on every whole tick")

# T4: two arrows that add show only the difference of their ticks
turn = (F(4, 5), F(3, 5))
def squares(m, d): a, b = times(turn, m), times(turn, m + d); return (a[0] + b[0]) ** 2 + (a[1] + b[1]) ** 2
table = [squares(0, d) for d in range(6)]
check("T4 only the difference in ticks shows", all(squares(m, d) == table[d] for m in range(30) for d in range(6)), "one tick turns the arrow by (4 + 3i)/5; for differences 0 to 5 the square of the sum is " + ", ".join(f"{float(v):.2f}" for v in table) + ", whatever they share up to 29 ticks")

if __name__ == "__main__":
    print(f"{sum(results.values())} of {len(results)} pass")
    json.dump(results, open(os.path.join(here, "results.json"), "w"), indent=1)
