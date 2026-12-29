"""Checks for 4.1.7.8: the arithmetic behind the two-target test, in exact fractions. The script fails if a check doesn't hold.

Inputs are the ones Reality Check's quantum mechanics sheet declares for target G13 (with their sources there),
plus the speed of light. Nothing here is a new prediction: it is known physics, worked through once.
"""
from fractions import Fraction as F

h = F(662607015, 10**42)            # quantum of action, J s (exact, SI 2019)
m = F(167492750056, 10**38)         # neutron mass, kg (CODATA 2022)
pi = F(314159265358979, 10**14)     # as typed in Reality Check
lam = F(18796, 10**14)              # neutron wavelength, m (Littrell, Allman, Werner 1997)
area = F(3026, 10**6)               # enclosed area, m^2 (same source)
g = F(98001, 10**4)                 # local gravity at the reactor, m/s^2 (worked out for the site from the standard gravity formula, not measured there)
c = F(299792458)                    # speed of light, m/s (exact)
tick = F(1, 10**24)                 # length of one tick in seconds: put in (any length below the full turn will do)

def show(name, value, unit=""):
    print(f"{name:<58} {float(value):.6g} {unit}")

ok = True
def check(name, passed):
    global ok
    ok = ok and passed
    print(("PASS  " if passed else "FAIL  ") + name)

print("1. The numbers")
gain = g / c**2
speed = h / (m * lam)
compton = m * c**2 / h
time_gap = g * area / (speed * c**2)
turns = compton * time_gap
phase = 2 * pi * turns
show("ticks gained per tick for each metre up, g/c^2", gain, "per m")
show("neutron speed h/(m lambda)", speed, "m/s")
show("arrow turns a second, m c^2/h", compton, "per s")
show("time the high road gains, g A/(v c^2)", time_gap, "s")
show("that is, whole turns of the arrow", turns)
show("phase", phase, "rad")
window = (F(22125, 100), F(22398, 100))
check("phase lies in Reality Check's G13 window 221.25 to 223.98 rad", window[0] <= phase <= window[1])
check("it is exactly Reality Check's own formula 2 pi lambda m^2 g A / h^2", phase == 2 * pi * lam * m * m * g * area / (h * h))

print("\n2. One number read twice: ticks gained per metre, as a share of g/c^2")
print("clocks  (Galileo 5 and 6, Delva et al. 2018):  1 + (0.19 +/- 2.48) e-5")
low, high = window[0] / phase, window[1] / phase
print(f"neutron (Littrell et al. 1997, two analyses):  {float(low):.4f} to {float(high):.4f}")
check("the clock value 1 lies inside the neutron's range", low <= 1 <= high)

print("\n3. Whole ticks")
turn_per_tick = compton * tick
show("turns of the arrow in one tick", turn_per_tick)
check("one tick turns the arrow by less than half a turn", turn_per_tick < F(1, 2))
check("the gap is not a whole number of turns", turns != int(turns))
u = speed / (2 * c)                          # the leg's step is n((1+u^2)/(1-u^2), c 2u/(1-u^2))
height, length = F(3026, 10**5), F(1, 10)    # any two with height x length = area
leg_ticks = -((-length) // (speed * tick))   # rounded up to a whole tick
x = leg_ticks * (1 + u*u) / (1 - u*u)
y = leg_ticks * (c * tick) * 2 * u / (1 - u*u)
check("that step is n whole ticks: (x + y/c)(x - y/c) = n^2", (x + y/(c*tick)) * (x - y/(c*tick)) == leg_ticks**2)
show("own ticks on the level leg, n", leg_ticks)
show("leg length it gives", y, "m")
hundredths = 200 * pi * turn_per_tick * leg_ticks * (g * height / c**2)
show("phase from n ticks times the clock's gain", hundredths, "x 0.01 rad")
check("rounded up to a whole hundredth it is 22379, inside 22125 to 22398", -((-hundredths) // 1) == 22379)

print("\n4. Which roads: the count along the roads as gravity really bends them")
v_high = speed - g * height / speed          # first order: v'^2 = v^2 - 2 g H
t_low, t_high = length / speed, length / v_high
rate_low = 1 - speed**2 / (2 * c**2)
rate_high = 1 + g * height / c**2 - v_high**2 / (2 * c**2)
undisturbed = g * height * t_low / c**2
real = t_high * rate_high - t_low * rate_low
show("tick gap on undisturbed roads, g H T/c^2", undisturbed, "s")
show("height part on the real roads", t_high * g * height / c**2, "s")
show("speed part on the real roads (slower high leg)", (t_low * speed**2 - t_high * v_high**2) / (2 * c**2), "s")
show("later arrival of the high leg, T g H/v^2", t_high - t_low, "s")
show("bare own-time gap on the real roads", real, "s")
speed_part = (t_low * speed**2 - t_high * v_high**2) / (2 * c**2)
check("the speed part is half the height part, same sign (to 1 part in 10^6)", abs(speed_part / undisturbed - F(1, 2)) < F(1, 10**6))
check("the later arrival is far bigger than both (more than 10^10 times)", (t_high - t_low) > 10**10 * undisturbed)

print("\nAll checks passed" if ok else "\nSOME CHECKS FAILED")
raise SystemExit(0 if ok else 1)
