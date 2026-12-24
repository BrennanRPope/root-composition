"""One step, two targets: does a step of the theory pass relativity and quantum theory at once?

The reusable check of page 3.3.3.4. A step is anything that says what two far-apart readings of one entangled pair write:
a list of earlier logs (`starts`), and a rule that gives the two values for each order of writing. Everything is exact:
whole numbers and fractions, no floating point.

    from two_targets import Step, judge, table
    print(table([judge(Step("my step", starts, a_then_b, b_then_a, settings))]))

A step passes relativity when nothing anyone can read depends on which reading was written first: the same table of
answers in both orders, and no signal from either side. It passes quantum theory when that table is the half-turn rule's
and its CHSH sum comes within `CLOSE` of 2 sqrt 2 from below. `changed` is not a pass or a fail: it is the share of
values that would be different had the other reading been written first, which says whether the step needs an order
nobody can read. A step that can't be tested yet is entered with `untested(name, relativity=why, quantum=why)`.
"""
from collections import Counter
from fractions import Fraction as F

CLOSE = F(1, 1000)          # how near 2 sqrt 2 a fraction score must come: S > 0 and (S + CLOSE)^2 >= 8

# Directions on a circle with fraction coordinates, so every correlation is a fraction. 119, 120, 169 is the
# Pythagorean triple whose legs differ by one, so (120, 119)/169 is as near 45 degrees as a small fraction gets.
P, Q = F(120, 169), F(119, 169)
USUAL = {"A": [(F(1), F(0)), (F(0), F(1))], "B": [(P, Q), (P, -Q)]}


def dot(u, v): return u[0] * v[0] + u[1] * v[1]


class Step:
    """a_then_b(start, a, b) and b_then_a(start, a, b) give (A's value, B's value), each +1 or -1, or None for a value
    that does not exist yet when its reading is over. a and b number the settings, 0 or 1. `waits` says in words what
    a reader has not got when the other hasn't read yet."""
    def __init__(self, name, starts, a_then_b, b_then_a, settings=USUAL, waits=""):
        self.name, self.starts, self.settings, self.waits = name, list(starts), settings, waits
        self.rule = {"AB": a_then_b, "BA": b_then_a}

    def odds(self, order, a, b):
        """The exact table of answers at settings a, b."""
        c = Counter(self.rule[order](s, a, b) for s in self.starts)
        return {xy: F(n, len(self.starts)) for xy, n in c.items() if n}


PAIRS = [(a, b) for a in (0, 1) for b in (0, 1)]


def correlation(t): return sum((x * y * p for (x, y), p in t.items()), F(0))


def chsh(step, order="AB"):
    """|CHSH| with the minus sign on whichever pair suits the settings (the pair whose correlation is the odd one)."""
    e = {p: correlation(step.odds(order, *p)) for p in PAIRS}
    return max(abs(sum(e.values()) - 2 * e[p]) for p in PAIRS)


def judge(step):
    same = all(step.odds("AB", a, b) == step.odds("BA", a, b) for a, b in PAIRS)
    def share(order, side, a, b):
        return sum((p for xy, p in step.odds(order, a, b).items() if xy[side] == 1), F(0))
    silent = all(share(o, 0, a, 0) == share(o, 0, a, 1) and share(o, 1, 0, a) == share(o, 1, 1, a)
                 for o in ("AB", "BA") for a in (0, 1))
    changed = {}
    for side, who in ((0, "A"), (1, "B")):
        n = sum(step.rule["AB"](s, a, b)[side] != step.rule["BA"](s, a, b)[side]
                for s in step.starts for a, b in PAIRS)
        changed[who] = F(n, 4 * len(step.starts))
    S = chsh(step)
    half_turn = all(step.odds("AB", a, b).get((x, y), F(0)) ==
                    (1 - x * y * dot(step.settings["A"][a], step.settings["B"][b])) / 4
                    for a, b in PAIRS for x in (1, -1) for y in (1, -1))
    quantum = half_turn and S * S <= 8 <= (S + CLOSE) ** 2
    return {"name": step.name, "relativity": same and silent, "quantum": quantum, "same odds": same, "silent": silent,
            "half turn": half_turn, "score": S, "changed": changed, "waits": step.waits}


def untested(name, relativity="", quantum=""):
    """A step one or both targets can't judge yet. Give the reason for each column that is open."""
    return {"name": name, "relativity": relativity or True, "quantum": quantum or True, "untested": True}


def counts(row):
    """A step counts when both columns pass, or when an open column says plainly why it can't be tested yet."""
    return all(row[c] is True or isinstance(row[c], str) for c in ("relativity", "quantum"))


def word(v): return "passes" if v is True else "fails" if v is False else "not yet: " + v


def table(rows):
    out = ["| Step | Relativity | Quantum | Score | Values changed by the swap |", "|---|---|---|---|---|"]
    for r in rows:
        if r.get("untested"):
            out.append(f"| {r['name']} | {word(r['relativity'])} | {word(r['quantum'])} | | |"); continue
        ch = max(r["changed"].values())
        note = f"{float(100 * ch):.1f}%" if ch else ("none; " + r["waits"] if r["waits"] else "none")
        out.append(f"| {r['name']} | {word(r['relativity'])} | {word(r['quantum'])} | {float(r['score']):.4f} | {note} |")
    return "\n".join(out)


# ---- The first steps judged -------------------------------------------------------------------------------------------
def dot_ab(a, b): return dot(USUAL["A"][a], USUAL["B"][b])


D = 2 * 169                                             # every (1 + a.b)/2 at the usual settings is a whole number / D
HIDDEN = [(c, u) for c in (1, -1) for u in range(D)]    # a coin and a number from 0 to D - 1, fixed in the earlier log


def _disagree(s, a, b): return s[1] < D * (1 + dot_ab(a, b)) / 2


def shared_start():
    """Both answers were settled at the source: A answers the coin, B the opposite, except on its last setting."""
    f = lambda s, a, b: (s[0], -s[0])
    return Step("Both answers settled at the start", HIDDEN, f, f)


def hidden_order():
    """The reading written first takes the coin (B the opposite); the second then disagrees or agrees by the
    half-turn chance, read off the hidden number. Deterministic: the start fixes every value, given the order."""
    ab = lambda s, a, b: (s[0], -s[0] if _disagree(s, a, b) else s[0])
    ba = lambda s, a, b: (s[0] if _disagree(s, a, b) else -s[0], -s[0])
    return Step("Fixed log with a write order nobody can read", HIDDEN, ab, ba)


def one_entry():
    """Both settings and both results are one entry, written when both are in. There is no first reading."""
    f = lambda s, a, b: (s[0], -s[0] if _disagree(s, a, b) else s[0])
    return Step("One entry for the whole pair", HIDDEN, f, f,
                waits="the first reader has no value until the far end is read")


def least_change():
    """Forty earlier logs at score 14/5 with the fewest changes possible (Lean, forty_runs_*). Its table is not the
    half turn's, so it is a bound, not a model of the pair."""
    starts = [(p, q, s, m) for m in (1, 1, 0, 0, 0) for p in (0, 1) for q in (0, 1) for s in (0, 1)]
    val = lambda bit: 1 if bit else -1
    A = lambda s, a: s[2] ^ (a & (1 - s[1]))
    B = lambda s, b: s[2] ^ (b & (1 - s[0])) ^ ((1 - s[0]) & (1 - s[1]))
    fix = lambda s, a, b: s[3] & (a == s[0]) & (b == s[1])
    return Step("Fewest changes at score 14/5 (a bound)", starts,
                lambda s, a, b: (val(A(s, a)), val(B(s, b) ^ fix(s, a, b))),
                lambda s, a, b: (val(A(s, a) ^ fix(s, a, b)), val(B(s, b))))


def two_way_box():
    """The most any order-aware log could write: it always wins. Same odds both ways, silent, and past 2 sqrt 2."""
    starts = [(p, q, s, 1) for p in (0, 1) for q in (0, 1) for s in (0, 1)]
    k = least_change()
    return Step("A log that always wins (nothing stops it but the half turn)", starts, k.rule["AB"], k.rule["BA"])


def sharp_reading():
    """The sharp rule of 3.3.3 (E5) on the lopsided pair (3/5, 4/5): the second reader sees the far choice.
    In 25ths: A reading along z leaves B up in 9 of 25; A reading along x leaves B's z-part at -7/25, sharp: never up."""
    starts = range(50)
    def ab(s, a, b):
        if a == 0: up = s < 18; return (1 if up else -1, 1 if up else -1)
        return (1 if s < 25 else -1, -1)
    return Step("A sharp reading rule on a lopsided pair", starts, ab, ab)


def first_steps():
    return [shared_start(), hidden_order(), one_entry(), sharp_reading(), least_change(), two_way_box()]


if __name__ == "__main__":
    print(table([judge(s) for s in first_steps()]))
