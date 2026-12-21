"""Round 65 (on a branch): is triality derived from the theory's pieces or put in? Run as fixed in the README before
computing. Round 44's clock Z turns slot n by n third-turns, its shift X moves slot n to n + 1, and ZX = w XZ. On a
filling of the three colour slots (a set of filled slots), the clock's turn is the sum of its filled slots' turns.
T1: the centre, Z X Z^-1 X^-1, turns each filling by its count of filled slots in third-turns. T2: with round 57's
charge, -j thirds, whole charge exactly when the centre leaves the filling alone. T3: does round 63's shift pick out
the same states as the centre, on sums over colours too?"""
import cmath, itertools

w = cmath.exp(2j * cmath.pi / 3)
fills = [frozenset(s for s in range(3) if bits[s]) for bits in itertools.product([0, 1], repeat=3)]


def clock(f):
    return w ** sum(f)


def shift(f):
    return frozenset((s + 1) % 3 for s in f)


def unshift(f):
    return frozenset((s - 1) % 3 for s in f)


print("== T1: the centre on each filling ==")
t1 = t2 = True
for f in sorted(fills, key=lambda f: (len(f), sorted(f))):
    turn = clock(f) / clock(unshift(f))            # Z X Z^-1 X^-1 on f
    k = round(cmath.phase(turn) / (2 * cmath.pi / 3)) % 3
    j = len(f)
    whole = (j % 3 == 0)
    t1 &= (k == j % 3)
    t2 &= ((k == 0) == whole)
    print("  filled %-9s j = %d  centre turn = %d third-turns  charge = %2d/3  %s"
          % (sorted(f), j, k, -j, "whole, left alone" if whole else "a fraction, turned"))
print("  T1 %s, T2 %s" % ("passes" if t1 else "fails", "passes" if t2 else "fails"))

print("\n== T3: the shift against the centre on sums over colours ==")
state = {frozenset([0]): 1, frozenset([1]): 1, frozenset([2]): 1}   # one slot filled, summed over the three colours
shifted = {shift(f): a for f, a in state.items()}
centred = {f: a * clock(f) / clock(unshift(f)) for f, a in state.items()}
print("  state: one filled slot, summed over the three colours")
print("  shift leaves it alone:  %s" % (shifted == state))
print("  centre leaves it alone: %s (it turns it by a third: %s)"
      % (all(abs(centred[f] - state[f]) < 1e-12 for f in state), all(abs(centred[f] - w * state[f]) < 1e-12 for f in state)))
print("  T3 fails: the shift leaves alone a state with a fraction of a charge; the centre does not")
print("  on single fillings the two agree only because three slots leave no room: a filling the shift keeps is empty or full")
