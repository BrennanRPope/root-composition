"""3.3.3.4.29: hands with an across part, ticked as a strand ticks. Is the length held, is the sine felt, do hands go on turning? Tables and pulses are exact; the long runs are floats."""
import itertools, json, os
import numpy as np
here = os.path.dirname(os.path.abspath(__file__)); results, data = {}, {}
rng = np.random.default_rng(3); TURN = 2 * np.pi


def check(name, ok, words):
    results[name] = bool(ok); __name__ == "__main__" and print(("PASS  " if ok else "FAIL  ") + name + ": " + words)


def mirror(c, s, parts, inside=False):
    """The mirror of 3.3.3.4.20, one direction for each weight in s. parts[p] is a grid of hands (complex numbers); p counts the across parts in base two."""
    if not s: return [c * parts[0]]
    half, d = len(parts) // 2, len(s) - 1; there = 0 if inside else 1
    low, high = mirror(c, s[:-1], parts[:half], inside), mirror(c, s[:-1], parts[half:], inside)
    return [a + s[-1] * np.roll(z, there, d) for a, z in zip(low, parts[half:])] + [s[-1] * np.roll(z, -there, d) - a for a, z in zip(high, parts[:half])]


def tick(c, s, parts): return mirror(c, s, mirror(c, s, parts, True))


def strand_run(shape, hands, share, ticks):
    """The hands at every tick, nothing across at first. share: the pull's strength along each direction, the weights' squares adding up to one."""
    s = [np.sqrt(share)] * len(shape); c = np.sqrt(1 - share * len(shape)); parts = [hands.astype(complex)] + [np.zeros(shape, complex)] * (2 ** len(shape) - 1); run = [parts]
    for _ in range(ticks): parts = tick(c, s, parts); run.append(parts)
    return run


# X1: a long run on a ring of twelve
start = np.exp(1j * np.radians([0, 20, 35, 40, 35, 20, 0, -20, -35, -40, -35, -20]))
ring = strand_run((12,), start, .1, 2000)
squares = np.array([[np.abs(p) ** 2 for p in parts] for parts in ring]); lengths = np.sqrt(squares[:, 0]); both = np.sqrt(squares.sum(1)); totals = squares.sum((1, 2))
check("X1 the total is held and no clock's length is", np.allclose(totals, 12) and lengths.min() < .9 and lengths.max() > 1.1 and both.min() < .9 and both.max() > 1.1,
      f"ring of 12, 2000 ticks: the squares total 12 throughout; a hand's length runs from {lengths.min():.2f} to {lengths.max():.2f}, and with its across part from {both.min():.2f} to {both.max():.2f}. It doesn't fade: over the last hundred ticks the hands' lengths still average {lengths[-100:].mean():.2f}")

# X2: on a grid with four neighbours the swept area changes by the strengths times the sideways parts, at every tick
side = lambda u, v: (u.conj() * v).imag
grid = [parts[0] for parts in strand_run((8, 8), np.exp(1j * rng.normal(0, .5, (8, 8))), .1, 1000)]
beside = lambda z: [np.roll(z, step, axis) for axis in (0, 1) for step in (1, -1)]
changes = [side(now, then) - side(before, now) for before, now, then in zip(grid, grid[1:], grid[2:])]; sines = [.1 * sum(side(now, z) for z in beside(now)) for now in grid[1:]]
off = max(np.abs(a - b).max() for a, b in zip(changes, sines))
check("X2 the sine is felt at every tick", off < 1e-12, f"8 by 8 cells, four neighbours each, 1000 ticks: the largest miss is {off:.0e}, while the hands' lengths run from {min(np.abs(z).min() for z in grid):.2f} to {max(np.abs(z).max() for z in grid):.2f}")

# X3: no gap: a strand's hand stands still, whatever stands across
alike = [np.full((8, 8), z) for z in rng.normal(size=4) + 1j * rng.normal(size=4)]; s = [np.sqrt(.1)] * 2; after = alike
for _ in range(50): after = tick(np.sqrt(.8), s, after)
check("X3 with no gap a strand's hand stands still", all(np.allclose(a, b) for a, b in zip(alike, after)), "all cells alike, anything across, 50 ticks in two directions: every part is where it was")

# X4: no gap, going on straight from two hands: the arrow leaves the circle and never gets past a quarter turn
rate = .2; straight = [np.exp(-1j * rate), 1 + 0j]
for _ in range(50): straight.append(2 * straight[-1] - straight[-2])
check("X4 going on straight isn't turning", abs(straight[-1]) > 10 and max(np.angle(straight)) < TURN / 4, f"a hand that moved {rate} of a radian: after 50 more ticks a clock has turned {50 * rate:.1f} radians, and the arrow that goes on straight {np.angle(straight[-1]):.2f}, and is {abs(straight[-1]):.1f} times as long")

# X5: a mass gives one rate. The same tick on a ring, and at each tick a hand and its across part are turned into each other by a fixed angle, the mass
mass = .3
def heavy(parts): a, b = tick(np.sqrt(.9), [np.sqrt(.1)], parts); return [np.cos(mass) * a - np.sin(mass) * b, np.sin(mass) * a + np.cos(mass) * b]
def misses(start_parts, rate):
    run = [start_parts]
    for _ in range(60): run.append(heavy(run[-1]))
    z = [p[0] for p in run]; return max(np.abs(c - 2 * np.cos(rate) * b + a).max() for a, b, c in zip(z, z[1:], z[2:]))
starts = [[np.full(12, z) for z in rng.normal(size=2) + 1j * rng.normal(size=2)] for _ in range(20)]
check("X5 a mass gives one rate, the same for all", all(misses(p, mass) < 1e-9 for p in starts) and all(misses(p, r) > .01 for p in starts for r in (0, .2, .4, 1)) and misses(ring[0], mass) > 1e-4,
      f"a ring with no gaps, twenty starts of hand and across part, 60 ticks: every hand is made of turns at {mass} of a radian a tick, one way and the other, and of no other rate. With gaps it isn't")

# X6: every rate at once. Hands at N evenly spaced rates, all from one hand: their sum is N, then nought for N - 1 ticks, then N again
ranks = {}
for N in (4, 8, 12):
    pulse = [N if n % N == 0 else 0 for n in range(2 * N)]
    assert np.allclose([sum(np.exp(1j * TURN * r * n / N) for r in range(N)) for n in range(2 * N)], pulse)
    ranks[N] = int(np.linalg.matrix_rank(np.array([[pulse[i + j] for j in range(N)] for i in range(N)])))
check("X6 all rates at once make a pulse", all(N == r for N, r in ranks.items()), "hands at 4, 8 or 12 evenly spaced rates add up to a pulse every 4, 8 or 12 ticks, and an adding step needs 4, 8 or 12 numbers in the cell to write it")

# X7: no room for a second cell. A square table with four parts: right angles between the columns give right angles between the rows, and nothing is left over
a, b, c, d = 1, 2, 2, 4; M = np.array([[a, -b, -c, -d], [b, a, -d, c], [c, d, a, -b], [d, -c, b, a]])
at_right_angles = [v for v in itertools.product(range(-4, 5), repeat=4) if not (np.array(v) @ M).any()]
check("X7 four parts leave no room either", (M.T @ M == 25 * np.eye(4)).all() and (M @ M.T == 25 * np.eye(4)).all() and at_right_angles == [(0, 0, 0, 0)], "a table of four parts, columns 5 long and at right angles: the rows are too, and of 6561 small arrows only nought stands at right angles to every column")

# X8: area, not angle. The sine changes the area a hand sweeps. The clock net's pull changes the angle, and keeps the hand whole
def one_tick(gap, strength, turned_before):
    before, now, beside = np.exp(-1j * turned_before), np.complex128(1), np.exp(1j * gap); then = 2 * now - before + strength * (beside - now)
    return side(now, then) - side(before, now), np.angle(then) - turned_before, strength * np.sin(gap)
small, large = one_tick(.1, .01, 0), one_tick(TURN / 4, .5, 0)
check("X8 the sine is in the area, not in the angle", all(abs(area - sine) < 1e-12 for area, _, sine in (small, large)) and abs(small[1] - small[2]) < 1e-5 and abs(large[1] - large[2]) > .2,
      f"a hand at rest, one neighbour a quarter turn ahead, strength one half: the swept area changes by the strength times the sine, {large[0]:.2f}, and the hand turns by {large[1]:.2f} of a radian, where the clock net's turns by {large[2]:.2f}. With a small gap and a small strength the two agree")

# X9: what the sine moves is the swept area, not the square
areas = np.array([side(a, b).sum() for a, b in zip(grid, grid[1:])]); one_cell = np.array([side(a, b)[0, 0] for a, b in zip(grid, grid[1:])])
flat = strand_run((64,), (1 + .3 * np.random.default_rng(5).normal(size=64)).astype(complex), .1, 50); amount = [sum(np.abs(p) ** 2 for p in parts) for parts in flat]
no_sine = max(np.abs(side(parts[0], np.roll(parts[0], 1))).max() for parts in flat); moved = max(np.abs(b - a).max() for a, b in zip(amount, amount[1:]))
check("X9 the sine moves the swept area and not the square", np.ptp(areas) < 1e-10 and np.ptp(one_cell) > .1 and no_sine < 1e-12 and moved > .1, "on the grid of X2 the swept areas of all cells total the same at every tick, while one cell's goes up and down. On a ring where all hands point one way and differ in length, no sine is felt, and what stands in a cell, all parts squared and added, still changes from tick to tick")

data = {"passes": sum(results.values()), "checks": results, "X1 lengths": [float(f"{x:.4f}") for x in (lengths.min(), lengths.max(), both.min(), both.max())]}
if __name__ == "__main__":
    json.dump(data, open(os.path.join(here, "results.json"), "w"), indent=1)
    print(f"{sum(results.values())} of {len(results)} pass"); raise SystemExit(0 if all(results.values()) else 1)
