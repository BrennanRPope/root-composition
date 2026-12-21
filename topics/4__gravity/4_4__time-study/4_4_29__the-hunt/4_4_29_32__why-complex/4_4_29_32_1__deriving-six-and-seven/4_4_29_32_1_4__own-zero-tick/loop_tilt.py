"""Round 86: light going round a loop, and the phase. Run as fixed in the README before computing. The turn left behind
by going round a loop at speed v (Thomas precession) is computed two ways: as the area of the velocity's loop on the
saddle-shaped space of velocities (a regular polygon of many sides, summed from hyperbolic triangles), and from the
precession rate (gamma - 1) times v over r integrated over one loop for two loop sizes. Speeds as fractions of light's."""
import math

NEED = -7.88e-7          # round 85: relative change of the phase that fits the measured muon


def holonomy_polygon(v, n=20000):
    """Area of a regular hyperbolic n-gon whose vertices sit at rapidity eta from the centre (the turn left per loop)."""
    eta = math.atanh(v)
    apex = 2 * math.pi / n
    # base angle beta of the isosceles triangle with two sides eta and apex angle `apex` (hyperbolic trigonometry)
    beta = math.atan(1 / (math.cosh(eta) * math.tan(apex / 2)))
    return n * (math.pi - apex - 2 * beta)


def holonomy_rate(v, r, steps=100000):
    g = 1 / math.sqrt(1 - v * v)
    w = v / r; T = 2 * math.pi / w; dt = T / steps
    return sum((g - 1) * w * dt for _ in range(steps))


print("== The turn left per loop, over one loop's angle ==")
for v in (1e-3, 1e-2, 0.1, 0.5, 0.9, 0.99, 0.999999):
    g = 1 / math.sqrt(1 - v * v)
    print("  v = %-9g polygon %.6e, formula 2 pi (gamma - 1) / 2 pi = %.6e" % (v, holonomy_polygon(v) / (2 * math.pi), g - 1))
print("  at light's speed gamma is infinite, so the turn per loop has no finite value")

print("\n== Test 1, sign ==")
print("  the turn is backward, against the loop's own sense, so it reduces the angle swept: the muon's sign -> passes")

print("\n== Test 2, size from the theory's own speeds ==")
print("  at rest: change 0 (needed %+.2e) -> fails" % NEED)
print("  at light's speed: change without limit -> fails")
g_need = 1 - NEED
v_need = math.sqrt(1 - 1 / g_need ** 2)
print("  the speed that would give the needed change: %.4e of light's (%.0f km/s)" % (v_need, v_need * 299792.458))

print("\n== Test 3, a tighter loop ==")
for r in (1.0, 0.01):
    print("  v = 0.1, loop radius %g: turn per loop %.9e" % (r, holonomy_rate(0.1, r)))
print("  the same for both sizes -> fails: a tighter loop at the same speed tilts it the same")
