"""4.1.7.3: the outer arrows cancel, for paths with one turn. Everything here is exact: whole numbers and fractions."""
import json, os
from fractions import Fraction as F
from math import comb, isqrt
here = os.path.dirname(os.path.abspath(__file__)); results = {}


def check(name, ok, words):
    results[name] = bool(ok); __name__ == "__main__" and print(("PASS  " if ok else "FAIL  ") + name + ": " + words)


# light speed 1; home is the ticks of the clock that stays; an arrow is a pair of fractions
def turn_time(home, out, back): return F(home * home + out * out - back * back, 2 * home)
def to_the_side(home, out, back): return F((home * home - (out + back) ** 2) * (home * home - (out - back) ** 2), 4 * home * home)     # squared
def times(a, b): return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]
def plus(a, b): return a[0] + b[0], a[1] + b[1]
def scale(k, a): return k * a[0], k * a[1]
def square(a): return a[0] ** 2 + a[1] ** 2
def powers(w, top):
    out = [(F(1), F(0))]
    for _ in range(top): out.append(times(out[-1], w))
    return out


TICKS = {"3, 4, 5": (F(3, 5), F(4, 5)), "4, 3, 5": (F(4, 5), F(3, 5)), "21, 20, 29": (F(21, 29), F(20, 29)), "40, 9, 41": (F(40, 41), F(9, 41))}      # what one tick does to the arrow
def ways(home): return [(out, back) for out in range(1, home + 1) for back in range(1, home + 1) if to_the_side(home, out, back) > 0]
def total(home, w, weight=lambda lost: 1):
    p = powers(w, home); s = (F(0), F(0))
    for k in range(2, home): s = plus(s, scale((k - 1) * weight(home - k), p[k]))
    return s
def turns_in_three_ways(home):
    """Paths that take any number of turns between staying and going either way at 3/5: how many lose each number of ticks."""
    found = {}
    for pairs in range(home + 1):                                                 # so many ticks to each side take 5/2 of the home clock's ticks a pair
        stay = F(home) - F(5, 2) * pairs
        if stay >= 0 and stay.denominator == 1: found[home - int(stay) - 2 * pairs] = comb(int(stay) + 2 * pairs, 2 * pairs) * comb(2 * pairs, pairs)
    return found


if __name__ == "__main__":
    # S1: the turn is where the formula says: two legs of whole ticks that come home
    places = [(home, out, back) for home in range(2, 41) for out, back in ways(home)]
    check("S1 the ticks fix the place of the turn", all((t := turn_time(h, a, b)) ** 2 - (y := to_the_side(h, a, b)) == a * a and (h - t) ** 2 - y == b * b and 0 < t < h for h, a, b in places), f"{len(places)} turns, with up to 40 ticks at home")
    # S2: as many ways as the count says
    def tally(home): c = {}; [c.__setitem__(home - a - b, c.get(home - a - b, 0) + 1) for a, b in ways(home)]; return c
    check("S2 one way fewer for each tick more that is lost", all(tally(h) == {lost: h - lost - 1 for lost in range(1, h - 1)} for h in range(2, 41)), "with 12 ticks at home: " + ", ".join(map(str, tally(12).values())))
    # S3: the exact line, and that the total is short
    exact, short = True, True
    for w in TICKS.values():
        off = (1 - w[0], -w[1]); twice = times(off, off)
        for home in (2, 3, 7, 20, 60):
            s, straight = total(home, w), powers(w, home)[home]; left = plus(times(twice, s), times((home - 1 - (home - 2) * w[0], -(home - 2) * w[1]), straight))
            exact &= left == times(w, w); short &= square(times(twice, s)) <= (2 * (home - 1)) ** 2
    check("S3 all but one arrow's length is the straight path's own", exact and short, "4 sizes of tick, 5 lengths of wait")
    # S4: how short. Not in Lean: these numbers, and that paths far from the straight one can be faded out
    home, w = 200, TICKS["4, 3, 5"]; whole = total(home, w); many = (home - 1) * (home - 2) // 2
    fade = lambda lost: max(F(0), 1 - F(lost, 40)); faded = total(home, w, fade); apart = plus(whole, scale(-1, faded)); kept = sum((home - lost - 1) for lost in range(1, 40))
    check("S4 the far paths can be faded out", square(whole) < 320 ** 2 and square(apart) * 400 < square(whole) and 2 * kept < many, f"{many} arrows come to {isqrt(int(square(whole)))} arrow lengths; faded to nothing at 40 lost ticks, which leaves out {many - kept} of them, the total moves by under a twentieth")
    # S5: with many turns the counts grow with the loss at first, and the total is far longer than the straight path's one arrow
    growing = turns_in_three_ways(20); sizes = []
    for home in (20, 40, 80):
        p = powers(w, home); s = (F(0), F(0)); c = turns_in_three_ways(home)
        for lost, number in c.items(): s = plus(s, scale(number, p[home - lost]))
        sizes.append(square(s) / sum(c.values()) ** 2)
    check("S5 with many turns they don't cancel", growing[0] < growing[1] < growing[2] < growing[3] and all(x > F(1, 4) for x in sizes) and turns_in_three_ways(5) == {0: 1, 1: 6}, "20 ticks at home: " + ", ".join(f"{n} lose {lost}" for lost, n in growing.items()) + "; share of the arrows' whole length left at 20, 40, 80: " + ", ".join(f"{float(x) ** .5:.2f}" for x in sizes))
    print(f"{sum(results.values())} of {len(results)} pass")
    json.dump(results, open(os.path.join(here, "results.json"), "w"), indent=1)
