"""Round 87: can a helix set the loop speed? Run as fixed in the README before computing. The Thomas turn per loop of
a body on a helix (speed along the axis a, speed round b, total speed s, all as fractions of light's) is computed as the
area its velocity's loop encloses on the space of velocities (the hyperboloid model of the saddle), summed from
triangles fanned out from the velocity along the axis, and compared with 2 pi (gamma' - 1), gamma' for the speed round
seen from the frame riding along the axis, b times gamma(a)."""
import math

NEED = -7.88e-7


def point(u):
    g = 1 / math.sqrt(1 - sum(x * x for x in u))
    return (g, g * u[0], g * u[1], g * u[2])


def mink(p, q):
    return p[0] * q[0] - p[1] * q[1] - p[2] * q[2] - p[3] * q[3]


def angle(A, B, C):
    """Angle at A between the geodesics to B and to C."""
    tB = [b - mink(A, B) * a for a, b in zip(A, B)]
    tC = [c - mink(A, C) * a for a, c in zip(A, C)]
    nB, nC = math.sqrt(-mink(tB, tB)), math.sqrt(-mink(tC, tC))
    return math.acos(max(-1.0, min(1.0, -mink(tB, tC) / (nB * nC))))


def turn_per_loop(a, b, n=4000):
    C = point((0.0, 0.0, a))
    P = [point((b * math.cos(2 * math.pi * k / n), b * math.sin(2 * math.pi * k / n), a)) for k in range(n)]
    area = 0.0
    for k in range(n):
        X, Y = P[k], P[(k + 1) % n]
        area += math.pi - angle(C, X, Y) - angle(X, C, Y) - angle(Y, C, X)
    return area


def formula(a, b):
    bp = b / math.sqrt(1 - a * a)
    return 2 * math.pi * (1 / math.sqrt(1 - bp * bp) - 1), bp


print("== Check of the method: a helix below light's speed ==")
for a, b in ((0.0, 0.1), (0.5, 0.1), (0.9, 0.05)):
    t = turn_per_loop(a, b); f, bp = formula(a, b)
    print("  along %.2f, round %.2f: area %.6e, formula %.6e (speed round in the axial frame %.4f)" % (a, b, t, f, bp))

print("\n== H1: light on a helix (total speed approaching light's) ==")
for psi_deg in (10, 45, 80):
    psi = math.radians(psi_deg)
    row = []
    for eps in (1e-2, 1e-4, 1e-6):
        s = 1 - eps
        a, b = s * math.cos(psi), s * math.sin(psi)
        f, bp = formula(a, b)
        row.append("s = 1 - %.0e: speed round %.8f, turn %.3e" % (eps, bp, f / (2 * math.pi)))
    print("  pitch %2d degrees from the axis: %s" % (psi_deg, "; ".join(row)))
print("  the speed round in the axial frame reaches light's at every pitch, so the turn has no limit -> fails")

print("\n== H2: the theory's own helix (time's) ==")
print("  axis along time: motion along it is not a velocity in space, so no Thomas turn (change 0) -> fails")
print("  turning round it at light's speed: the turn has no limit -> fails")

print("\n== H3: the fit, recorded only ==")
bp_need = math.sqrt(1 - 1 / (1 - NEED) ** 2)
for a in (0.0, 0.5, 0.9, 0.99):
    b = bp_need * math.sqrt(1 - a * a)
    print("  along %.2f: speed round %.4e of light's (%.0f km/s) gives the needed change" % (a, b, b * 299792.458))
print("  a pitch can be chosen to give it at any speed along the axis below light's; nothing in the theory chooses it")
