"""Helpers for page 4.4.36: the size of a place as a whole number of steps, ticking by core result 2.11. Plain Python, exact.
Events sit on a checkerboard of light rays: (row t, place x) with t + x even. The size at row t + 1 is
left + right - before + push, where push is minus c for each content turn between the four events."""
from fractions import Fraction


def grow(rows, wide, first, second, turns, c):
    """Sizes on the checkerboard: first and second give the sizes on rows 0 and 1; turns[t, x] counts the content turns in the
    light cell whose earliest event is (t, x) and whose latest is (t + 2, x). The board narrows by one place a side per row."""
    size = {(t, x): (first, second)[t](x) for t in (0, 1) for x in range(-wide, wide + 1) if (t + x) % 2 == 0}
    for t in range(2, rows + 1):
        for x in range(-wide + t, wide - t + 1):
            if (t + x) % 2 == 0:
                size[t, x] = size[t - 1, x - 1] + size[t - 1, x + 1] - size[t - 2, x] - c * turns.get((t - 2, x), 0)
    return size


def corners(size, t, x, m, n):
    """First + last - left - right for the patch from event (t, x), m light steps to the right and n to the left."""
    return size[t, x] + size[t + m + n, x + m - n] - size[t + m, x + m] - size[t + n, x - n]


def inside(turns, t, x, m, n):
    return sum(turns.get((t + i + j, x + i - j), 0) for i in range(m) for j in range(n))


def soft_tick(now, before, strength):
    """One row of the same tick at another strength, on a ring: next = 2 now - before + strength (left + right - 2 now)."""
    n = len(now)
    return [2 * now[i] - before[i] + Fraction(strength) * (now[i - 1] + now[(i + 1) % n] - 2 * now[i]) for i in range(n)]


def ring_tick(now, before, push):
    """The size tick at strength 1 on a ring, every place at once: next = left + right - before + push."""
    n = len(now)
    return [now[i - 1] + now[(i + 1) % n] - before[i] + push[i] for i in range(n)]


def sizes_kept(now, before):
    """Axiom 3c's quantity for the sizes alone, between two rows: motion squared plus stretch, halved."""
    n = len(now)
    motion = sum((a - b) ** 2 for a, b in zip(now, before))
    return (motion + sum((now[(i + 1) % n] - now[i]) * (before[(i + 1) % n] - before[i]) for i in range(n))) / 2
