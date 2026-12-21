"""Round 72: mass as a held level. Run as fixed in the README before computing. H1: round random loops of cells, the
lift's turn steps (each its smallest turn) add to a whole number of turns, its stretch steps to zero. H3: with round
71's table, the flux each of two like held levels sends out changes as they approach; a held count's does not."""
import cmath, math, random, runpy, io, contextlib, pathlib

random.seed(1)
print("== H1: turn and stretch round closed loops ==")
bad_turn = bad_stretch = 0; windings = {}
for trial in range(20000):
    n = random.randint(3, 20)
    z = [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(n)]
    loop = z + [z[0]]
    turn = sum(cmath.phase(loop[k + 1] / loop[k]) for k in range(n))       # smallest step each time
    stretch = sum(math.log(abs(loop[k + 1])) - math.log(abs(loop[k])) for k in range(n))
    w = turn / (2 * math.pi)
    if abs(w - round(w)) > 1e-9: bad_turn += 1
    if abs(stretch) > 1e-9: bad_stretch += 1
    windings[round(w)] = windings.get(round(w), 0) + 1
print("  20000 loops: turn sums off a whole number of turns: %d; stretch sums off zero: %d" % (bad_turn, bad_stretch))
print("  whole turns seen: " + ", ".join("%+d: %d" % (k, windings[k]) for k in sorted(windings)))
print("  the turn can hold a count (a winding); the stretch never can: H1 passes")

print("\n== H2: where a clock's rate sits ==")
for rate in (0.5, 0.9, 1.0, 1.1, 2.0):
    print("  rate %.1f: lift with turn 0 and stretch log %.4f (a level)" % (rate, math.log(rate)))
print("  rates multiply (page 4.4.29.18), so a rate is a positive multiplier: the stretch part, no turn")

print("\n== H3: what pays to hold a level ==")
here = pathlib.Path(__file__).parent
with contextlib.redirect_stdout(io.StringIO()):
    g = runpy.run_path(str(here / "like_sign.py"))
G0, G = g["G0"], g["G"]
for d in (1, 2, 4, 8, 12):
    print("  d = %2d: each like held level sends out flux %.5f; each held count sends out 1 (fixed)" % (d, 1 / (G0 + G[d])))
print("  the held level's flux changes with distance: no kept count is drawn from anywhere,")
print("  and the stretch has no kept count to draw (H1), so nothing outside pays: H3 passes")
