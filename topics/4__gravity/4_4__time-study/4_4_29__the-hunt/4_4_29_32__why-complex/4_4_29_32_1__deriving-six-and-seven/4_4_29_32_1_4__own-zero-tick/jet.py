"""Round 68 (rests on proposed axiom 8, under review): the whole jet between the raw value and the log ruler on the
quarter-turn dial. Run as fixed in the README before computing. The jet is the power series of
tau(a) = log(1 + i a)/i about a = 0; it converges for |a| < 1 and sums to tau there."""
import cmath


def jet(a, N):
    return sum((-1) ** (n + 1) * (1j) ** (n - 1) * a ** n / n for n in range(1, N + 1))


def tau(a):
    return cmath.log(1 + 1j * a) / 1j


tick = (cmath.exp(1j) - 1) / 1j
meet = 1 + 2j / 9
print("== J1: the tick's element (e^i - 1)/i, size %.4f ==" % abs(tick))
for N in (1, 2, 4, 8, 16, 32, 64, 128):
    print("  %4d terms: turn part %.6f" % (N, jet(tick, N).real))
print("  closed form tau = %.6f%+.6fi: the jet sums to one radian, the identity between the readings" % (tau(tick).real, tau(tick).imag))

print("\n== J2: the two-ninths quantity ==")
print("  the meeting's element 1 + 2i/9, size %.4f (above one)" % abs(meet))
for N in (8, 32, 128, 256, 512, 1024):
    print("  %4d terms: %.4f%+.4fi" % (N, jet(meet, N).real, jet(meet, N).imag))
print("  partial sums grow without end; the closed form, by continuation, has turn part %.6f, not one" % tau(meet).real)
r = 2 / 9
print("  two ninths as a real element: jet sums to %.6f%+.6fi, turn part %.6f (= arctan of two ninths), not one"
      % (jet(r, 64).real, jet(r, 64).imag, tau(r).real))

print("\n== J3: which reading does the jet carry? ==")
print("  tick element size %.4f < 1: inside; meeting element size %.4f > 1: outside" % (abs(tick), abs(meet)))
print("  the jet alone carries the tick but not the meeting; the meeting's log reading needs the closed form")
print("  (the edge is where 1 + i a can reach zero, the lift with no turn defined, at a = i)")
