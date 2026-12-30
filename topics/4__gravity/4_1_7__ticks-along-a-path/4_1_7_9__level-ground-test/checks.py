"""Checks for 4.1.7.9 (the level-ground test): the measured numbers, and the count's and the rivals' beside them. The rules are on the page, section 4. The script fails if a check doesn't hold. Under a second."""
import math
h, m, c, e = 6.62607015e-34, 9.1093837139e-31, 299792458.0, 1.602176634e-19   # put in: the 2019 units, and the electron's mass (CODATA 2022)
COMPTON = h/(m*c)*1e12                      # picometres of place, for one tick a picometre of light travel long, that make one whole turn
def per_tick(volts): return 1 + volts*e/(m*c*c)                # a: time that passes for each tick
RULES = {"the count":           lambda a: a*a - 1,             # s squared
         "A stagger v":         lambda a: 1 - 1/(a*a),
         "B a fiftieth more":   lambda a: (a*a - 1)*1.02**2,
         "B a fiftieth less":   lambda a: (a*a - 1)/1.02**2,
         "C no stagger":        lambda a: 0,
         "E slow-speed stripes": lambda a: 2*(a - 1)}
def stripes(rule, volts):                   # no stagger never adds up to a whole turn: a stripe without end
    s = math.sqrt(RULES[rule](per_tick(volts)))
    return COMPTON/s if s else math.inf

ok = True
def check(name, passed):
    global ok
    ok = ok and passed
    print("   " + ("PASS  " if passed else "FAIL  ") + name)

print("One whole turn: %.6f picometres" % COMPTON)
print("\n1. Moving clocks (lithium ions, 0.338 of light's speed): rate squared + speed squared must be 1 to 5 parts in 10^9")
v = 0.338
rate = 1/math.hypot(1, v/math.sqrt(1-v*v))  # n/x, from the leg's place for each tick, y/n
print("   the count: rate %.6f; D, clocks that never slow: off by %.4f" % (rate, v*v))
check("the count meets it", abs(rate*rate + v*v - 1) <= 5e-9)
check("D, clocks that never slow, is turned away", abs(1 + v*v - 1) > 5e-9)

print("\n2. Slow electrons, 54 volts: 162 to 172 picometres")
for r in RULES: print("   %-21s %.3f" % (r, stripes(r, 54)))
def inside(r): return 162 <= stripes(r, 54) <= 172
check("the count is inside", inside("the count"))
check("C is outside: turned away", not inside("C no stagger"))
check("A, both of B and E are inside, so slow electrons don't catch them", all(inside(r) for r in RULES if r[0] in "ABE"))

print("\n3. Fast electrons: the measured wavelength, from distances on the plate and silicon's cell. No voltage in it")
CELL, PLATE = 543.1020511, 332395.4         # picometres (NIST, CODATA 2018); thousandths of a millimetre (source, Table 8)
measured = []
for (hkl, dist) in (((2,2,0), 9304.1), ((4,2,2), 16125.3), ((4,4,0), 18626.2), ((4,2,2), 16125.3), ((2,2,0), 9304.6)):
    theta = math.atan(dist/PLATE)/2
    lam = 2*CELL/math.sqrt(sum(i*i for i in hkl))*math.sin(theta); measured.append(lam)
    print("   spot %d%d%d at %8.1f: %.5f picometres" % (*hkl, dist, lam))
lo, hi = min(measured), max(measured)
print("   smallest %.5f, largest %.5f, mean %.5f" % (lo, hi, sum(measured)/5))
LEAN_SMALLEST, LEAN_LARGEST = 537314, 537360  # typed into Lean, in 100,000ths: smallestMeasured rounded down, largestMeasured rounded up
check("Lean's smallest and largest are these two, rounded outward", LEAN_SMALLEST == math.floor(lo*1e5) and LEAN_LARGEST == math.ceil(hi*1e5))
w = stripes("the count", 50000)
off = max(abs(w - x)/x for x in measured)
print("   the count at the printed 50 kilovolts: %.5f; off by %.2f percent at most" % (w, 100*off))
check("the count agrees to one percent with all five", off <= .01)
print("   the rivals, at their closest for any voltage from 49.5 to 50.5 kilovolts (steps of 1 volt):")
for r in RULES:
    if r != "the count":
        near = min(abs(stripes(r, 49500+i) - x)/x for i in range(1001) for x in measured)
        print("      %-21s %s" % (r, "off by at least %.2f percent" % (100*near) if near < math.inf else "no stripes"))
        check(r + " is turned away", near > .01)

print("\nBeside it, not judged")
LAM = 5.37299                               # the wavelength the source prints, which is its measured voltage put through the usual formula
print("   source's printed wavelength %.5f against the measured mean: %.1f parts in 100,000 apart" % (LAM, 1e5*abs(LAM/(sum(measured)/5)-1)))
s2 = (COMPTON/LAM)**2; print("   it stands for %.0f volts" % ((math.sqrt(1+s2)-1)*m*c*c/e))
print("   muons in a ring: 2.197 x 29.327 = %.2f millionths of a second; measured 64.378 +- 0.026" % (2.197*29.327))

print("\nAll checks passed" if ok else "\nSOME CHECKS FAILED")
raise SystemExit(0 if ok else 1)
