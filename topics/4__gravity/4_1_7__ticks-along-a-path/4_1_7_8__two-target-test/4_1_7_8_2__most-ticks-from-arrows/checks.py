"""Checks for 4.1.7.8.2: two tries at getting the road from arrows, with ordinary computer numbers. Light's speed is one.
The road: rest on the ledge, where a clock counts `rate` ticks a second, until t. Then a run of 3 along the ground, where it counts 1. In all 9 seconds."""
import cmath, math, random
rate, whole, way = 1.25, 9.0, 3.0
ticks = lambda t: rate * t + math.sqrt((whole - t) ** 2 - way ** 2)
arrow = lambda turns: cmath.exp(2j * math.pi * turns)
last = whole - way
grid = [last * k / 600000 for k in range(600001)]
best = max(grid, key=ticks)
print(f"The road of most ticks sets off at {best:.4f} s and counts {ticks(best):.4f} ticks.")

print("\nTry 1. Add one arrow for each moment of setting off. A tick turns an arrow by so many whole turns:")
print("turns a tick | moments within a quarter turn of the best | share of the sum they and their neighbours give")
for turns in (1, 4, 16, 64):
    step = last / 200000
    near = [k * step for k in range(200001) if abs(ticks(k * step) - ticks(best)) * turns < .25]
    wide = near[-1] - near[0]
    def fade(t):                                    # a window that opens and closes softly, three times as wide
        x = abs(t - best) / (3 * wide / 2)
        return math.cos(math.pi * x / 2) ** 2 if x < 1 else 0.0
    total = sum(arrow(turns * ticks(k * step)) for k in range(200001)) * step
    kept = sum(fade(k * step) * arrow(turns * ticks(k * step)) for k in range(200001)) * step
    print(f"{turns:12d} | {near[0]:.3f} to {near[-1]:.3f}, {wide:.3f} wide{'':14s} | {abs(kept) / abs(total):.3f}")
print("The right place, but never one road: four times the turning halves the width. And it needs a rule that things go where arrows line up.")

print("\nTry 2. A crowd at rest on the ledge, added over five roads down a ramp drawn at random. Turning at the foot, in turns a second (a tick turns by a tenth):")
random.seed(3)
speeds = []
for trial in range(4):
    ramp = [(random.uniform(.2, 3), cmath.rect(random.uniform(.2, 1), random.uniform(0, 6.283))) for _ in range(5)]
    foot = lambda m: sum(w * arrow(.1 * rate * (m - d)) for d, w in ramp)
    turned = cmath.phase(foot(.01) / foot(0)) / (2 * math.pi) / .01
    dilation = turned / .1; speeds.append(math.sqrt(1 - 1 / dilation ** 2))                            # on the ground a clock counts one
    print(f"ramp {trial + 1}: {turned:.6f}, so a tick takes {dilation:.6f} s on the ground: speed {math.sqrt(1 - 1 / dilation ** 2):.6f}")
print(f"The road of most ticks runs along the ground at speed {way / (whole - best):.6f}.")
if abs(best - 4) > 1e-4 or any(abs(s - way / (whole - best)) > 1e-4 for s in speeds):
    raise SystemExit(1)
