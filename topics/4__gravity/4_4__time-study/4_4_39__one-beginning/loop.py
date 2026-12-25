"""Helpers for page 4.4.39: a log that starts from one event, whose two strands meet each other, so space is a loop that grows.
The accounts are those of 4.4.38 (room, gain, toll; by turns; a split at room for two). New: a split may be unequal. Needs only numpy."""
from math import log
import numpy as np

ONE = 2 ** 40


class Loop:
    """share: (a, b), the larger part of a split is a out of b. pace: the part of the gain, and of the toll, that goes
    with the larger part of the room; halves unless said otherwise. gain: events' worth of room the first account earns a row.
    start: how many equal first events (1 is the page's case). larger: which side gets the larger part of the room, "hand" (the way the account was
    going) or "first" (always left). toll(t, rows): called once at row t=since; gives each account's toll as a part of its gain.
    n[t]: events in row t. at[t][k]: the first event that birth k of row t writes. tolls[t]: running total of toll along row t."""

    def __init__(self, rows, gain, share=(2, 3), pace=(1, 2), room=1.0, start=1, larger="hand", since=None, toll=None):
        room = np.full(start, int(room * ONE), np.int64)
        wage = np.full(start, int(gain * ONE) // start, np.int64)
        tolls = np.zeros(start, np.int64)
        self.n, self.at, self.tolls, self.rooms, self.total = [start], [None], [np.zeros(start + 1)], [room], [int(room.sum())]
        for t in range(1, rows + 1):
            if t == since:
                tolls = toll(room, wage)
            left = t % 2 == 1                                # birth k lies between events k and k + 1 of the row before, round the loop
            if not left:
                room, wage, tolls = (np.roll(v, -1) for v in (room, wage, tolls))
            room = room + wage
            hit = room >= 2 * ONE
            k = 1 + hit
            at = np.concatenate([[0], np.cumsum(k)])
            i = at[:-1][hit]
            out = []
            for v, (p, q) in ((room, share), (wage, pace), (tolls, pace)):
                big = v[hit] // q * p + v[hit] % q * p // q
                w = np.repeat(v, k)
                keep_left = not left if larger == "hand" else True
                w[i], w[i + 1] = (big, v[hit] - big) if keep_left else (v[hit] - big, big)
                out.append(w)
            room, wage, tolls = out
            wage = wage - tolls
            self.n.append(len(room))
            self.at.append(at)
            self.tolls.append(np.concatenate([[0], np.cumsum(tolls.astype(float))]))
            self.rooms.append(room)
            self.total.append(int(room.sum()))
        self.wage = wage
        self.drift = np.cumsum([0.0] + [0.5 / n for n in self.n[:-1]])       # birth k lies half a step to the right of event k

    def index(self, t, place):
        """The event of row t at a place, given in turns round the loop."""
        return int(round((place - self.drift[t]) * self.n[t]))

    def follow(self, t0, i0, side):
        """The events a light ray passes, one per row, both ways in time, by the convention of 4.4.35. Indices run on past the end of a row, once more round the loop."""
        pos = np.empty(len(self.n), np.int64)
        pos[t0] = i = i0
        for t in range(t0 + 1, len(self.n)):
            q, k = divmod(i if side == "R" else i - 1, self.n[t - 1])
            pos[t] = i = q * self.n[t] + (self.at[t][k] if side == "R" else self.at[t][k + 1] - 1)
        i = i0
        for t in range(t0, 0, -1):
            q, r = divmod(i, self.n[t])
            k = int(np.searchsorted(self.at[t][:-1], r, "right")) - 1
            new = self.at[t][k + 1] - self.at[t][k] == 2 and r == self.at[t][k] + (side == "R")
            pos[t - 1] = i = q * self.n[t - 1] + k + ((side == "R") if new else (side == "L"))
        return pos

    def past(self, t0, i0):
        """How many events lie behind (t0, i0), itself included."""
        r, l = self.follow(t0, i0, "R")[:t0 + 1], self.follow(t0, i0, "L")[:t0 + 1]
        return int(np.minimum(l - r + 1, self.n[:t0 + 1]).sum())


def bend(h, t0, i0, t1, i1, corner=0.25, lines=5):
    """The patch between the light rays from event (t0, i0) to event (t1, i1), as on 4.4.35: log(first * last / (left * right)) of its corner counts,
    and the toll inside it, its soft edge taken into account."""
    tm = (t0 + t1) // 2
    ra, la = (int(h.follow(t0, i0, s)[tm]) for s in "RL")
    rb, lb = (int(h.follow(t1, i1, s)[tm]) for s in "RL")
    wr, wl = int((ra - rb) * corner), int((lb - la) * corner)
    late_r, early_r = [h.follow(tm, i, "R") for i in (rb, rb + wr)], [h.follow(tm, i, "R") for i in (ra - wr, ra)]
    early_l, late_l = [h.follow(tm, i, "L") for i in (la, la + wl)], [h.follow(tm, i, "L") for i in (lb - wl, lb)]

    def count(r, l):
        return int(np.maximum(0, np.minimum(r[1], l[1]) - np.maximum(r[0], l[0])).sum())
    first, last, left, right = count(early_r, early_l), count(late_r, late_l), count(late_r, early_l), count(early_r, late_l)
    ks = [(k + 0.5) / lines for k in range(lines)]

    def rays(s, spots):
        return np.array([h.follow(tm, int(i), s) for i in spots])
    past = np.maximum(rays("R", [rb + k * wr for k in ks])[:, None], rays("L", [la + k * wl for k in ks])[None]).reshape(lines ** 2, -1)
    beyond = np.minimum(rays("R", [ra - k * wr for k in ks])[:, None], rays("L", [lb - k * wl for k in ks])[None]).reshape(lines ** 2, -1)
    inside = 0.0
    for t in range(len(h.n)):
        if h.tolls[t][-1] > 0:
            lo, hi = np.maximum(past[:, None, t], -10 ** 9), beyond[None, :, t]
            up_to = [(v // h.n[t]) * h.tolls[t][-1] + h.tolls[t][v % h.n[t]] for v in (lo, np.maximum(lo, hi))]
            inside += float((up_to[1] - up_to[0]).mean())
    return log(first * last / (left * right)), inside, (first, last, left, right)


def pay(room, gain, toll, hand):
    """The step of an account for 4.4.38's log, which is born one event at a time: the same rule as above."""
    room += gain
    if room < 2 * ONE:
        return [(room, gain - toll, toll)]
    big, g, c = room // 3 * 2 + room % 3 * 2 // 3, gain // 2, toll // 2
    parts = [(big, g, c), (room - big, gain - g, toll - c)]
    return [(r, g - c, c) for r, g, c in (parts[::-1] if hand else parts)]


def radar(h, t, i, away):
    """A place sends light to event (t, i) and gets it back: the geometric mean of its past counts at sending and return, over the event's own count.
    away: how far off the place is, in turns round the loop. None if it was sent before the beginning or comes back after the end."""
    n = np.array(h.n)
    out, back = h.follow(t, i, "L") / n + h.drift, h.follow(t, i, "R") / n + h.drift
    place = i / h.n[t] + h.drift[t] + away
    sent, home = np.nonzero(out[:t + 1] >= place)[0], np.nonzero(back[t:] >= place)[0]
    if not len(sent) or not len(home):
        return None
    a, b = sent[-1], t + home[0]
    return (h.past(a, h.index(a, place)) * h.past(b, h.index(b, place))) ** 0.5 / h.past(t, i)


def splits(room, pace, top):
    """When the accounts grown from one split, in order, as the total room at that moment; rows made very short, so nothing is rounded to a row.
    room: the larger part of the room; pace: the part of the gain that goes with it. Where the accounts lie doesn't matter for this."""
    at, gain, out = np.array([2.0]), np.array([1.0]), []
    while len(at):
        out.append(at)
        at = np.concatenate([at + 2 * (1 - room) / (gain * pace), at + 2 * room / (gain * (1 - pace))])
        gain = np.concatenate([gain * pace, gain * (1 - pace)])
        at, gain = at[at < top], gain[at < top]
    return np.sort(np.concatenate(out))


def uneven(room, pace, top):
    """How far the number of events strays from steady growth over the last two doublings: in events, and as a part of all events."""
    at = splits(room, pace, top)
    n = np.arange(1, len(at) + 1)
    late = at > top / 4
    n, at = n[late], at[late]
    off = n - (n * at).sum() / (at * at).sum() * at
    return float(np.ptp(off)), float(np.ptp(off) / n[-1])


def round_trips(h, t, i, gain, speed=0.0):
    """Light sent both ways round the loop from event (t, i) by an observer, who gets both back: his own time to each return, and the growth of the past
    count at the first. speed: how fast the observer crosses the places, as a rapidity; 0 rides with the growth."""
    n, rows = np.array(h.n), np.arange(len(h.n))
    out = [h.follow(t, i, s) / n + h.drift for s in "RL"]
    own = np.linspace(0, 80 * t, 400001)
    time, far = t + own * np.cosh(speed), own * np.sinh(speed)       # a straight line in flat spacetime, seen from the beginning
    clock, angle = np.sqrt(time ** 2 - far ** 2), np.arctanh(far / time)
    place = i / n[t] + h.drift[t] + np.interp(rows, clock, angle) / (1.5 * gain)     # one turn of the loop is a rapidity of 1.5 times the gain
    home = [t + np.nonzero(way * (ray - place)[t:] >= 1)[0][0] for way, ray in zip((1, -1), out)]
    r = home[0]
    grown = h.past(r, h.index(r, place[r])) / h.past(t, i)
    return [float(np.interp(v, clock, own)) for v in home], grown
