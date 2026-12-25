"""Helpers for page 4.4.35: a history grown row by row, in which content at a place lowers how many new strands start there.
Row t+1 has one event between every two neighbours of row t: the right strand of one meets the left strand of the next. Where a
start is due, that event splits into two neighbours: one takes the right strand and a new left one, the other the left strand and
a new right one. So every event has two strands in and two out, at most one of them new on each side. Needs only numpy."""
import numpy as np
from math import log

GOLD, SILVER = (5 ** 0.5 - 1) / 2, 2 ** 0.5 - 1            # spread successive starts evenly over a place, and places over their turns


class Growth:
    """places: how many; per: events per place in the first row; starts[p]: starts per row at place p; pull: how much one turn of
    content takes off the starts at its place, for good; content[p]: turns per row of what rests at p; movers: (row, place,
    right run, left run), a mark that follows strands and turns after each run. Each place saves up its starts and makes one when a
    whole one is due. rnd: put it at a random spot of the place, for comparison."""

    def __init__(self, places, per, starts, content, pull, rows, movers=(), rnd=None):
        n = places * per
        x = (np.arange(n) + 0.5) / per                       # x: which place an event belongs to; bookkeeping only
        st, self.content = np.array(starts, float), np.array(content, float)
        credit, number = np.arange(places) * SILVER % 1.0, np.zeros(places)     # what is due so far; starts made so far
        self.places, self.rows = places, [x]
        self.cum = [None]                                    # cum[t][k]: starts left of crossing k in row t
        self.size, self.starts, self.runs_out, self.turns = [n], [st], None, []
        marks = [None] * len(movers)
        for t in range(1, rows + 1):
            y = (x[1:] + x[:-1]) / 2
            m, dx = len(y), np.gradient(y)
            if st.min() < 0 and self.runs_out is None:
                self.runs_out = t
            credit += np.maximum(st, 0)
            hit = np.zeros(m, bool)
            due = np.nonzero(credit >= 1)[0]                 # one start at each of these places, at the next evenly spread spot
            spot = due + (rnd.random(len(due)) if rnd is not None else (number[due] * GOLD + due * SILVER) % 1.0)
            hit[np.searchsorted(y, spot[(spot > y[0]) & (spot < y[-1])])] = True
            credit[due] -= 1
            number[due] += 1
            x = np.repeat(y, 1 + hit)
            second = (np.cumsum(1 + hit) - 1)[hit]
            x[second] += dx[hit] / 4
            x[second - 1] -= dx[hit] / 4
            c = np.concatenate([[0], np.cumsum(hit)])
            self.cum.append(c)
            self.size.append(len(x))
            self.rows.append(x)
            st = st - pull * self.content
            for j, (t0, place, right, left) in enumerate(movers):
                if t == t0:
                    marks[j] = [int(np.searchsorted(x, place)), "R", right]
                elif marks[j]:
                    i, side, left_over = marks[j]
                    i = i + c[i] if side == "R" else i - 1 + c[i]
                    left_over -= 1
                    if left_over == 0:
                        side, left_over = ("L", left) if side == "R" else ("R", right)
                        st[int(x[i])] -= pull
                        self.turns.append((t, int(i)))
                    marks[j] = [int(i), side, left_over]
            self.starts.append(st)

    def follow(self, t0, i0, side):
        """The events a strand passes, as one index per row, both ways in time. Before a strand's own start
        the ray goes on along the matching strand of the event it started from, the edge of what could have reached it."""
        pos = np.full(len(self.size), -10 ** 9)
        pos[t0] = i = i0
        for t in range(t0 + 1, len(self.size)):
            c, k = self.cum[t], (i if side == "R" else i - 1)
            if k < 0 or k >= len(c) - 1:
                pos[t:] = 10 ** 9 if k >= 0 else -10 ** 9
                break
            pos[t] = i = k + (c[k] if side == "R" else c[k + 1])
        i = i0
        for t in range(t0, 0, -1):
            c = self.cum[t]
            lo, hi = 0, len(c) - 2                           # the crossing k whose first event k + c[k] is the last one at or before i
            while lo < hi:
                mid = (lo + hi + 1) // 2
                lo, hi = (mid, hi) if mid + c[mid] <= i else (lo, mid - 1)
            new = c[lo + 1] > c[lo] and i == lo + c[lo] + (side == "R")
            pos[t - 1] = i = lo + ((side == "R") if new else (side == "L"))
        return pos


def bend(h, t0, x0, t1, corner=0.25, lines=5):
    """The patch between the light rays from an event at (row t0, place x0) to one at (row t1, same place). Four corner counts give
    the bend, log(first * last / (left * right)). Also returned: how many content turns lie inside, the patch's soft edge
    (the corners) taken into account, and the corner counts."""
    i0, i1 = np.searchsorted(h.rows[t0], x0), np.searchsorted(h.rows[t1], x0)
    tm = (t0 + t1) // 2
    ra, la = (h.follow(t0, i0, s)[tm] for s in "RL")
    rb, lb = (h.follow(t1, i1, s)[tm] for s in "RL")
    wr, wl = int((ra - rb) * corner), int((lb - la) * corner)
    late_r, early_r = [h.follow(tm, i, "R") for i in (rb, rb + wr)], [h.follow(tm, i, "R") for i in (ra - wr, ra)]
    early_l, late_l = [h.follow(tm, i, "L") for i in (la, la + wl)], [h.follow(tm, i, "L") for i in (lb - wl, lb)]

    def count(r, l):
        return int(np.maximum(0, np.minimum(r[1], l[1]) - np.maximum(r[0], l[0])).sum())
    first, last, left, right = count(early_r, early_l), count(late_r, late_l), count(late_r, early_l), count(early_r, late_l)
    ks = [(k + 0.5) / lines for k in range(lines)]
    past = [np.array([h.follow(tm, int(i), s) for i in at]) for s, at in
            (("R", [rb + k * wr for k in ks]), ("L", [la + k * wl for k in ks]))]
    beyond = [np.array([h.follow(tm, int(i), s) for i in at]) for s, at in
              (("R", [ra - k * wr for k in ks]), ("L", [lb - k * wl for k in ks]))]

    def inside(t, i):
        w = 1.0
        for a, b in zip(past, beyond):
            w = w * (a[:, t][:, None] <= i).mean(0) * (b[:, t][:, None] > i).mean(0)
        return w
    turns = 0.0
    rests = np.nonzero(h.content)[0]
    if len(rests):
        for t in range(len(h.size)):
            turns += float((inside(t, np.searchsorted(h.rows[t], rests + 0.5)) * h.content[rests]).sum())
    for t, i in h.turns:
        turns += float(inside(t, np.array([i]))[0])
    return log(first * last / (left * right)), turns, (first, last, left, right)
