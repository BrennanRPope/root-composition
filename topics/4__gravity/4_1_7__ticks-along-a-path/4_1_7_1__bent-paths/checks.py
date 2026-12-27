"""4.1.7.1: the ticks along a bent path. Everything here is exact: whole numbers and fractions."""
import json, os, random
from fractions import Fraction as F
here = os.path.dirname(os.path.abspath(__file__)); results = {}


def check(name, ok, words):
    results[name] = bool(ok); __name__ == "__main__" and print(("PASS  " if ok else "FAIL  ") + name + ": " + words)


# light speed 1; a leg is ((time, place), own ticks), with time^2 - place^2 = ticks^2
def leg(ratio, ticks): return (ticks * (ratio + 1 / ratio) / 2, ticks * (ratio - 1 / ratio) / 2), ticks
def area(u, v): return u[0] * v[1] - u[1] * v[0]
def size(u): return u[0] ** 2 - u[1] ** 2
def sharpness(u, v): return area(u, v) ** 2 / (size(u) * size(v))
def end(path): return sum(s[0] for s, _ in path), sum(s[1] for s, _ in path)
def ticks(path): return sum(n for _, n in path)
def turns(path, cost): return sum(cost(u, v) for (u, _), (v, _) in zip(path, path[1:]))


hump = [leg(F(r), 1) for r in (3, 2, F(3, 2), 1, F(2, 3), F(1, 2), F(1, 3))]
WAVE = hump + [((t, -x), n) for (t, x), n in hump]
rng = random.Random(4171)
def any_path(): return [leg(F(rng.randint(1, 9), rng.randint(1, 9)), rng.randint(1, 5)) for _ in range(rng.randint(2, 9))]
def home(path):
    """The same path, and then its legs again the other way, so that it ends where it began."""
    return path + [((t, -x), n) for (t, x), n in path]


paths = [any_path() for _ in range(2000)]; loops = [home(p) for p in paths]

# B1: the wavy line of the picture
check("B1 the wavy line has fewer ticks", end(WAVE) == (18, 0) and ticks(WAVE) == 14 and all(size(s) == n * n for s, n in WAVE), f"{len(WAVE)} legs of one tick each, {end(WAVE)[0]} units of time for the clock at home, {ticks(WAVE)} ticks for the one that went")

# B2: more ink, fewer ticks, for any path that comes back
moving = [p for p in loops if any(s[1] for s, _ in p)]
check("B2 a clock that went and came back counts less", all(end(p)[1] == 0 and ticks(p) < end(p)[0] for p in moving), f"in all {len(moving)} random paths that move and come back")

# B3: what each rival cost breaks. A cost that is never negative and undone is nought; each rival misses one of the two
corner = lambda u, v: F(area(u, v) != 0)
cut_off = lambda u, v: area(u, v) / 2
pairs = [(u, v) for p in paths for (u, _), (v, _) in zip(p, p[1:]) if area(u, v)]
never_less = {f.__name__ if f is sharpness else n: all(f(u, v) >= 0 for u, v in pairs) and all(f(v, u) >= 0 for u, v in pairs) for n, f in (("corner", corner), ("sharpness", sharpness), ("area", cut_off))}
undone = {n: all(f(u, v) + f(v, u) == 0 for u, v in pairs) for n, f in (("corner", corner), ("sharpness", sharpness), ("area", cut_off))}
check("B3 each assumption about turns is needed", never_less == {"corner": True, "sharpness": True, "area": False} and undone == {"corner": False, "sharpness": False, "area": True},
      f"on {len(pairs)} turns, a tick for each corner and a cost by sharpness never take away but aren't undone; the area cut off is undone but takes away")

# B4: with a tick for each corner the wavy line beats the clock at home; so does any cost for each corner, with corners enough
wavy_with_corners = ticks(WAVE) + turns(WAVE, corner); little = F(1, 100)
def zigzag(times): return [leg(F(2) if i % 2 == 0 else F(1, 2), F(1, times)) for i in range(2 * times)]
beats = next(k for k in range(1, 200) if ticks(zigzag(k)) + little * turns(zigzag(k), corner) > end(zigzag(k))[0])
check("B4 a cost for corners lets wiggling win", wavy_with_corners == 26 and wavy_with_corners > 18, f"{wavy_with_corners} against 18 on the picture; at a hundredth of a tick a corner, cutting one zigzag of 2 ticks into {beats} small ones is enough")

# B5: two paths that go round either side count the same, and the area between them doesn't
left, right = [((F(5), F(3)), 4), ((F(5), F(-3)), 4)], [((F(5), F(-3)), 4), ((F(5), F(3)), 4)]
check("B5 the area is a rival for the arrow", ticks(left) == ticks(right) and end(left) == end(right) and turns(left, cut_off) == -turns(right, cut_off) != 0, f"{ticks(left)} ticks each way round, and areas {turns(left, cut_off)} and {turns(right, cut_off)}")

if __name__ == "__main__":
    print(f"{sum(results.values())} of {len(results)} pass")
    json.dump(results, open(os.path.join(here, "results.json"), "w"), indent=1)
