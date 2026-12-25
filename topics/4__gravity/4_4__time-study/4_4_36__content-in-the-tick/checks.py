"""Checks for page 4.4.36: content as a push in the size tick. Plain Python, exact whole numbers and fractions except K11; about a second."""
import random
from fractions import Fraction as F
from math import cos, exp, pi
from tick import corners, grow, inside, ring_tick, sizes_kept, soft_tick

results = []


def check(name, ok, detail):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: {detail}", flush=True)


rnd = random.Random(36)
ROWS, WIDE = 60, 90


def mark(turns, t, x, right, left, rows):
    """A content mark that makes runs of light steps right, then left, and turns after each."""
    side, togo = 1, right
    while t < rows:
        t, x, togo = t + 1, x + side, togo - 1
        if togo == 0:
            side, togo = -side, (left if side > 0 else right)
            turns[t, x] = turns.get((t, x), 0) + 1


def patches(k, rows=ROWS):
    for _ in range(k):
        t, m, n = rnd.randrange(0, rows - 2), rnd.randrange(1, 20), rnd.randrange(1, 20)
        x = rnd.randrange(-15, 16)
        x += (t + x) % 2
        if t + m + n <= rows and abs(x) + m + n <= WIDE - rows:
            yield t, x, m, n


turns = {}
for x0, right, left in ((-14, 1, 1), (-13, 1, 1), (0, 2, 2), (6, 4, 1), (12, 1, 4), (4, 3, 5)):
    mark(turns, 0, x0, right, left, ROWS)
rough = {(t, x): rnd.randrange(-50, 50) for t in (0, 1) for x in range(-WIDE, WIDE + 1)}
s = grow(ROWS, WIDE, lambda x: rough[0, x], lambda x: rough[1, x], turns, 3)
tried = [(corners(s, *p), -3 * inside(turns, *p)) for p in patches(6000)]
check("K1 the corner sum of every patch is minus c times the content turns inside, exactly, for any first two rows and for marks at rest and on the move",
      all(a == b for a, b in tried), f"{len(tried)} patches, up to {max(-b // 3 for _, b in tried)} turns inside, none wrong")
e = grow(ROWS, WIDE, lambda x: rough[0, x], lambda x: rough[1, x], {}, 3)
flat = [corners(e, *p) for p in patches(6000)]
check("K2 empty space is flat, whatever the sizes begin as: the four corners balance", not any(flat), f"{len(flat)} patches from rough first rows, all 0")
low = min(s.values())
count = {k: 2 ** (v - low) for k, v in s.items()}
ok = all(count[t, x] * count[t + m + n, x + m - n] * 2 ** (3 * inside(turns, t, x, m, n)) == count[t + m, x + m] * count[t + n, x - n]
         for t, x, m, n in patches(1500))
check("K3 read as counts, with a step of size worth a factor 2: first × last × 2^(c × turns) = left × right, exactly", ok, "this is the bend of 4.4.35, with no smooth limit")

# ---- other strengths
n = 41
now, before = [F(rough[1, i]) for i in range(n)], [F(rough[0, i]) for i in range(n)]
off = {}
for nu in (F(1), F(1, 2), F(3, 4)):
    a, b = now, before
    nxt = soft_tick(a, b, nu)
    off[nu] = sum(1 for i in range(n) if nxt[i] + b[i] - a[i - 1] - a[(i + 1) % n] != 0)
check("K4 only strength 1 leaves empty space flat; below it the four corners of a light cell don't balance with nothing there", off[F(1)] == 0 and off[F(1, 2)] > 30 and off[F(3, 4)] > 30,
      f"unbalanced cells of {n}: " + ", ".join(f"strength {k}: {v}" for k, v in off.items()))

# ---- two faces of one rule
c = 4
rest = {(t, 0): 1 for t in range(0, ROWS, 2)}
v = grow(ROWS, WIDE, lambda x: c // 2 * abs(x), lambda x: c // 2 * abs(x), rest, c)
still = all(val == c // 2 * abs(x) for (t, x), val in v.items())
check("K5 one face: a mark at rest can sit in sizes that never change, smallest where it is, so clocks there run slowest", still,
      f"size {c // 2}·|x| kept for {ROWS} rows; the slope jumps by c at the mark")
full = {(t, x): 1 for t in range(ROWS) for x in range(-WIDE, WIDE + 1) if (t + x) % 2 == 0}
g = grow(ROWS, WIDE, lambda x: 0, lambda x: 100, full, 1)
par = all(val == 100 * t - t * (t - 1) // 2 for (t, x), val in g.items())
check("K6 the other face: content everywhere alike, and growth slows by c every row, for good", par, "next − now = now − before − c, in every place, for 60 rows")

# ---- crowding out, tried first
b_, cost, m_ = F(1, 50), F(1, 40), 7
size_, starts = [F(1000)], []
for _ in range(200):
    starts.append(b_ * size_[-1] - cost * m_)
    size_.append(size_[-1] + starts[-1])
same = all(starts[i + 1] - starts[i] == b_ * starts[i] for i in range(199))
check("K7 (a miss, kept) crowding out: if every event is as likely to split and each turn costs starts once, the change in starts is the chance times the starts: never less than 0 while strands only start",
      same and min(starts) > 0, "exact for 200 rows; content weakens empty space's own push and can't turn it into a pull")
fixed = [F(9) - cost * m_ for _ in range(50)]
check("K8 (a miss, kept) if a place has a fixed number of starts a row and turns take some of them once, resting content changes nothing after it arrives", len(set(fixed)) == 1, "starts per row stay equal, so the patch is flat by C3 of 4.4.35")

# ---- the tent and the dome
R = 40
ok = True
for x in range(0, R):
    S = R - x
    tent = 2 * S
    discounted = 2 * sum(F(2 * (R - t) - 1, 2 * R) for t in range(S))    # each row counted by the share of the stretch still inside, at mid-row
    ok &= tent == 2 * (R - x) and discounted == F(R * R - x * x, R)
check("K9 the tent becomes the dome if each turn is discounted by how much the patch has narrowed when it happens", ok,
      f"rows inside: 2(R − |x|); each times (width then ÷ full width): (R² − x²)/R, exactly, R = {R}")
# ---- which way does content push?
n = 24
here = [F(rnd.randrange(4)) for _ in range(n)]
u0, u1 = [F(rnd.randrange(-9, 9)) for _ in range(n)], [F(rnd.randrange(-9, 9)) for _ in range(n)]


def total(now, before, c):
    return sizes_kept(now, before) + c * sum(m * (a + b) / 2 for m, a, b in zip(here, now, before))


kept = mirrored = slides = True
for c in (F(3), F(-3)):
    a, b, a2, b2 = u1, u0, [-v for v in u1], [-v for v in u0]
    start = total(a, b, c)
    for _ in range(100):
        a, b = ring_tick(a, b, [-c * m for m in here]), a
        a2, b2 = ring_tick(a2, b2, [c * m for m in here]), a2
        kept &= total(a, b, c) == start
        mirrored &= a2 == [-v for v in a] and total(a2, b2, -c) == start
    slides &= total([v - 1000 * c for v in u1], [v - 1000 * c for v in u0], c) == start - 1000 * c * c * sum(here)
check("K10 sizes alone can't tell which way content pushes: swap big and small and −c becomes +c, with the same kept quantity; and with a push blind to the size it has no floor either way",
      kept and mirrored and slides, "kept exactly for 100 rows on a ring of 24, both signs; sliding all sizes lowers it without end")


def run(sign, h, time=6.0):
    """The size and a mark's energy together, in small steps h: the push is what lowers energy m·e^size, or the reverse."""
    n = round(4 / h)
    m = [2.0 if abs(i * h - 2) < 0.25 else 0.0 for i in range(n)]
    b = [0.3 * cos(pi * i * h / 2) for i in range(n)]
    a, seen = b[:], []
    for _ in range(round(time / h)):
        a, b = ring_tick(a, b, [-sign * h * h * w * exp(v) for w, v in zip(m, a)]), a
        if max(a) > 30:
            return seen, True
        seen.append(sizes_kept(a, b) / h + sign * h * sum(w * (exp(p) + exp(q)) / 2 for w, p, q in zip(m, a, b)))
    return seen, False


(down, ran), (up, off_) = run(1, 0.02), run(-1, 0.02)
finer = run(1, 0.01)[0]
drift = [max(e) - min(e) for e in (down, finer)]
check("K11 with the content's energy counted by the clock of its place, one floor for both picks −c: then the total stays at or above 0; the other way sizes run away",
      not ran and off_ and min(down) >= 0 and drift[1] < 0.6 * drift[0] < 0.1 * down[0], f"−c: total {down[0]:.2f}, kept to {drift[0]:.0e}, to {drift[1]:.0e} at half the step; +c: runs away after {len(up) * 0.02:.1f} units of time")
print(f"{sum(results)} of {len(results)} checks pass")
raise SystemExit(0 if all(results) else 1)
