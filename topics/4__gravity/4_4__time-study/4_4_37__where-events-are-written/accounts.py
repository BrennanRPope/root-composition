"""Helpers for page 4.4.37: a history that decides for itself where its next events go. The net of strands, following a light ray and
the bend of a patch come from page 4.4.35. Every event keeps an account of two whole numbers: its room, and what the room gains
each row. Needs only numpy."""
import pathlib
import sys
import numpy as np

sys.path.append(str(pathlib.Path(__file__).resolve().parents[1] / "4_4_35__content-sets-growth"))
from growth import Growth, bend

ONE = 2 ** 32                                               # room for one event; an account that reaches 2 * ONE splits
GOLD = (5 ** 0.5 - 1) / 2


def spread(n):
    """Numbers between 0 and 1, spread evenly however many are taken in a row."""
    return np.arange(n) * GOLD % 1.0


class Accounts(Growth):
    """places, per: how many places, and events in each at first (places are for reading the result only). gain[p]: how many events a
    row the accounts at place p earn between them. content[p]: content turns per row at place p, which take pull off those
    gains, for good.
    first(n): how full the first accounts are, 0 to 1. steady and hand are here so that the two misses can be run.
    carried: each account carries its own share of the content, so nothing is looked up at the place (page 4.4.38)."""

    def __init__(self, places, per, gain, content, pull, rows, first=spread, steady=True, hand="turns", carried=False):
        n = places * per
        x = (np.arange(n) + 0.5) / per
        p = x.astype(int)
        self.places, self.rows, self.cum, self.size, self.turns = places, [x], [None], [n], []
        self.content = np.array(content, float)
        full = first(n)
        size = 2 / (2 - full) if steady else 1 + full        # steady: many small rooms, few big ones, as splitting itself leaves them
        room = np.round(size * ONE).astype(np.int64)
        per_event = room.mean()                              # the room one event has on average: 2 ln 2 times ONE when steady
        total = np.bincount(p, room, places)
        wage = np.round(room * np.array(gain, float)[p] / total[p] * per_event).astype(np.int64)
        toll = np.round(pull * per_event * self.content[p] * room / total[p]).astype(np.int64)     # what content takes off a gain, a row
        self.first = (room, wage, toll)
        self.exact, self.short = True, None                  # exact: no row lost or made any room; short: first row a gain fell below 0
        for t in range(1, rows + 1):
            y = (x[1:] + x[:-1]) / 2
            left = t % 2 == 1 if hand == "turns" else True   # by turns an event hands its account to the right, then to the left
            room, wage, toll = (room[:-1], wage[:-1], toll[:-1]) if left else (room[1:], wage[1:], toll[1:])
            room = room + wage
            before = (int(room.sum()), int(wage.sum()))
            hit = room >= 2 * ONE
            k = 1 + hit
            second = (np.cumsum(k) - 1)[hit]
            dx = np.gradient(y)[hit]
            x = np.repeat(y, k)
            x[second] += dx / 4
            x[second - 1] -= dx / 4
            a, b = np.repeat(room, k), np.repeat(wage, k)
            a[second], b[second] = a[second] // 2, b[second] // 2
            a[second - 1] -= a[second]
            b[second - 1] -= b[second]
            room, wage, toll = a, b, np.repeat(toll, k)
            half = toll[second] // 2
            toll[second - 1] -= half
            toll[second] = half
            self.exact &= before == (int(room.sum()), int(wage.sum()))
            if carried:
                wage = wage - toll
            elif pull:
                p = np.clip(x.astype(int), 0, places - 1)
                here = np.bincount(p, room, places)
                wage = wage - np.round(pull * per_event * self.content[p] * room / here[p]).astype(np.int64)
            if pull and wage.min() < 0 and self.short is None:
                self.short = t
            self.cum.append(np.concatenate([[0], np.cumsum(hit)]))
            self.size.append(len(x))
            self.rows.append(x)
        self.room, self.wage, self.toll = room, wage, toll
