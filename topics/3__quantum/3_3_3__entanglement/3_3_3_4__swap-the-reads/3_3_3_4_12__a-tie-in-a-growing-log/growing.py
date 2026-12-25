"""3.3.3.4.12: a log grown birth by birth, with tied births. A birth waits for its parents and reads their records; whether it happens may depend on them.
A tie is (a, b, agree): whichever end is born first writes its coin, the other reads it across the tie. An end's record is (its setting, its answer)."""
class Rule:
    """parents[e]: the births e waits for. rest(e, records): e's record, or None if it never happens. setting(e, records): an end's setting."""
    def __init__(self, parents, ties, rest, setting): self.parents, self.ties, self.rest, self.setting = parents, ties, rest, setting
    def write(self, e, h, first, coins):
        read = lambda x: None if any(p not in h for p in self.parents[x]) else tuple(h[p] for p in self.parents[x])
        r = read(e)
        if r is None: return None
        for i, (a, b, agree) in enumerate(self.ties):
            if e in (a, b):
                here = self.setting(e, r)
                if e == (b if first[i] else a): return here, coins[i]
                other = a + b - e
                if other not in h: return None
                far, x = h[other]; return here, x ^ (not agree(*((here, far) if e == a else (far, here))))
        return self.rest(e, r)
def grow(rule, first, coins, rng):
    """Births in a random legal order, until none is ready. Returns the history and the order."""
    h, order, missing = {}, [], list(rule.parents)
    while True:
        ready = [(e, w) for e in missing for w in [rule.write(e, h, first, coins)] if w is not None]
        if not ready: return h, order
        e, w = rng.choice(ready); h[e] = w; order.append(e); missing.remove(e)
