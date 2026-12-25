"""Helpers for page 4.4.38: the history of 4.4.37 born one event at a time, with no rows. A birth happens where two strands meet; it
reads its two parents and writes one event, or two neighbours when there is room for two. Whole numbers only; plain Python."""
import heapq
import random

ONE = 2 ** 32


class Birth:
    __slots__ = ("left", "right", "events", "chain", "past", "count", "strands")


class Event:
    """room, gain, toll: the account (toll is what its content takes off the gain). hand: whether the account last went right.
    name: built from the parents' names alone, so the same event has the same name in every order."""
    __slots__ = ("room", "gain", "toll", "hand", "birth", "name")


def pay(room, gain, toll, hand=1):
    """One step of an account: room grows, and at room for two everything is shared between two events."""
    room += gain
    if room < 2 * ONE:
        return [(room, gain - toll, toll)]
    parts = [(v - v // 2, v // 2) for v in (room, gain, toll)]
    return [(parts[0][i], parts[1][i] - parts[2][i], parts[2][i]) for i in (0, 1)]


class Log:
    """first: the accounts of the first events, left to right. order: which ready birth comes next. "least behind", "longest chain",
    "deepest first", or a random.Random. depth: births whose longest chain is longer are not made, so every order stops at the same edge.
    pay: the step of an account. loop: the last first event is also a neighbour of the first one, so space closes up (both for page 4.4.39).
    pot: if set, that many places share one pot of gain each, read in birth order (the miss)."""

    def __init__(self, first, depth, order="least behind", pots=None, pay=pay, loop=False):
        self.births, self.ready, self.number, self.depth, self.order = [], [], 0, depth, order
        self.waiting, self.pay, self.toss = {}, pay, random.Random(0)     # toss: settles ties, the same way every run
        self.pots = dict.fromkeys(range(pots), 0) if pots else None
        row = []
        for i, (room, gain, toll) in enumerate(first):
            b = Birth()
            b.left = b.right = None
            b.chain, b.past, b.strands = 0, 0, 0
            self.write(b, [(room, gain, toll)], 1, (i,))
            row.append(b.events[0])
        for a, b in zip(row, row[1:]):
            self.offer(a, b)
        if loop:
            self.offer(row[-1], row[0])
        while self.ready:
            _, _, a, b, past = heapq.heappop(self.ready)
            self.bear(a, b, past)

    def write(self, b, accounts, hand, name):
        b.events = []
        for side, (room, gain, toll) in enumerate(accounts):
            e = Event()
            e.room, e.gain, e.toll, e.hand, e.birth = room, gain, toll, hand, b
            e.name = hash((name, side))
            b.events.append(e)
        b.count = 0
        b.past |= ((1 << len(b.events)) - 1) << self.number  # one bit per event: everything behind it, itself included
        self.number += len(b.events)
        b.count = b.past.bit_count()
        self.births.append(b)

    def offer(self, a, b):
        """Two neighbours exist, so the strands between them can meet: a birth is ready."""
        chain = 1 + max(a.birth.chain, b.birth.chain)
        if chain > self.depth:
            return
        past = a.birth.past | b.birth.past
        key = {"least behind": past.bit_count(), "longest chain": chain, "deepest first": -chain}.get(self.order) if isinstance(self.order, str) else self.order.random()
        heapq.heappush(self.ready, (key, self.number + self.toss.random(), a, b, past))

    def bear(self, a, b, past):
        new = Birth()
        new.left, new.right = a, b
        new.chain, new.past = 1 + max(a.birth.chain, b.birth.chain), past
        giver = a if a.hand else b
        accounts = self.pay(giver.room, giver.gain, giver.toll, giver.hand)
        if self.pots is not None:
            here = giver.toll                                # with pots, toll holds the number of the place
            self.pots[here] += giver.gain
            two = self.pots[here] >= ONE
            self.pots[here] -= ONE * two
            accounts = [(ONE, giver.gain, here)] * (1 + two)
        self.write(new, accounts, 1 - a.hand, (a.name, b.name))
        for x, y in zip(new.events, new.events[1:]):
            self.offer(x, y)
        # its neighbours are the births that share a parent with it
        for parent, mine, side in ((a, new.events[0], 1), (b, new.events[-1], 0)):
            other = self.waiting.pop(id(parent), None)
            if other is None:
                self.waiting[id(parent)] = mine
            else:
                self.offer(*((other, mine) if side else (mine, other)))

    def history(self):
        """What was written, with no trace of the order: every event's name and account."""
        return sorted((e.name, e.room, e.gain, e.toll) for b in self.births for e in b.events)


def far_apart(p, q):
    """Neither birth is behind the other."""
    both = p.past & q.past
    return both != p.past and both != q.past
