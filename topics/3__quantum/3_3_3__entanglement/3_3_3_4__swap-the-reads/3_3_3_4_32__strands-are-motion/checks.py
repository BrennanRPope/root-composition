"""3.3.3.4.32: does each strand add the same bit of motion to its clock? M1 to M3 are exact, in whole numbers; M4 and M5 are floats."""
import itertools, json, os
from math import lgamma
import numpy as np
here = os.path.dirname(os.path.abspath(__file__)); results = {}


def check(name, ok, words):
    results[name] = bool(ok); __name__ == "__main__" and print(("PASS  " if ok else "FAIL  ") + name + ": " + words)


# M1: every rule for what comes over one border, by the cell's own count and the two hands. On a ring of three cells, each sees the other two
counts, hands, most = (0, 1), (0, 1), (-1, 0, 1); reads = list(itertools.product(counts, hands, hands)); spot = {r: i for i, r in enumerate(reads)}
rules = np.array(list(itertools.product(most, repeat=len(reads)))); kept = np.ones(len(rules), bool)
for a, b, c in itertools.product(counts, repeat=3):
    for x, y, z in itertools.product(hands, repeat=3):
        kept &= sum(rules[:, spot[r]] for r in ((a, x, z), (a, x, y), (b, y, x), (b, y, z), (c, z, y), (c, z, x))) == 0
blind = np.all([rules[:, spot[0, x, y]] == rules[:, spot[1, x, y]] for x in hands for y in hands], axis=0); moving = (rules != 0).any(axis=1)
check("M1 strands that are kept come over whoever stands by", kept.any() and (kept & moving).any() and blind[kept].all() and not kept[blind].all(), f"of {len(rules)} rules by which nought or one strand goes over a border either way, {kept.sum()} keep the strands on a ring of three cells, {(kept & moving).sum()} of them with strands that do move, and none of them reads how many stand in the cell")

# M2: such a clock does exist. Whole numbers on a ring: the clock goes on as it went and is pulled by both gaps; one strand is `each` marks of motion
def ring_run(values, strands, each, zero, ticks):
    """Each cell's hand and its strands; the strands go by the gaps alone. Hands back the hands, the strands, and whether the motion was the strands' at every tick."""
    now, there = np.array(values), np.array(strands); before = now - (zero + each * there); seen, stood, same = [now], [there], True
    for _ in range(ticks):
        gaps = np.roll(now, 1) - now + np.roll(now, -1) - now
        there = there + gaps; before, now = now, 2 * now - before + each * gaps
        same &= bool((now - before == zero + each * there).all() and (there >= 0).all()); seen.append(now); stood.append(there)
    return np.array(seen), np.array(stood), same
def ring_gaps(seen): return np.roll(seen, 1, axis=1) - seen
values, strands = [0, 1, 0, 0, 2, 0], [60] * 6
plain, stood, same = ring_run(values, strands, 1, -7, 60); more, _, same_more = ring_run(values, [s + 25 for s in strands], 1, -7, 60)
check("M2 there is a clock that meets it all", same and same_more and (stood.sum(axis=1) == 360).all() and stood.min() < 60 < stood.max() and (ring_gaps(plain) == ring_gaps(more)).all() and (more - plain == 25 * np.arange(61)[:, None]).all(), f"a ring of six, 60 ticks: each clock's motion is its strands' at every tick, no strand is made or lost, and a cell holds from {stood.min()} to {stood.max()}. With 25 more standing by in every cell all the clocks run 25 marks a tick faster and every gap is the same")

# M3: a crowd that draws more
def doublings(count): return (count + 1).bit_length() - 1
crowd, motions = 0, []
for _ in range(8): motions.append((crowd, doublings(crowd))); crowd = 2 * crowd + 1
steps = all(doublings(2 * n + 1) == doublings(n) + 1 for n in range(2000)); rates = [doublings(n) for n in range(9)]
check("M3 if a crowd doubles, motion counts the doublings", steps and motions == [(2 ** j - 1, j) for j in range(8)] and len({b - a for a, b in zip(rates, rates[1:])}) > 1, f"the same gap adds one mark of motion to every crowd up to two thousand, and doubles it. With nought to eight strands the motion is {rates}: some strands add to it and some don't")


# M4: the strands of 3.3.3.4.30 in two cells. A page says how many stand in the second; `share` of them there on average, and a hand turned by the angle
def start(strands, share, angle):
    n = np.arange(strands + 1); size = .5 * np.array([lgamma(strands + 1) - lgamma(k + 1) - lgamma(strands - k + 1) for k in n]) + .5 * n * np.log(share) + .5 * (strands - n) * np.log(1 - share)
    return np.exp(size) * np.exp(1j * angle * n)
def come_over(strands, share, angle, go):
    """How many come over into the second cell in one exchange, on average."""
    n = np.arange(strands); hop = np.sqrt((n + 1) * (strands - n)); values, vectors = np.linalg.eigh(np.diag(hop, 1) + np.diag(hop, -1))
    record = start(strands, share, angle); after = (vectors * np.exp(1j * np.arcsin(go) * values)) @ (vectors.T @ record); where = np.arange(strands + 1)
    return float((where * np.abs(after) ** 2).sum() - (where * np.abs(record) ** 2).sum())
go, angle = .002, 1.
def turned_part(strands, uneven):
    """What comes over because of the turn: half of what the angle and its mirror give between them."""
    share = .5 * (1 + uneven); return .5 * (come_over(strands, share, angle, go) - come_over(strands, share, -angle, go))
uneven = [0, .1, .25, .5, .75, .9]; even_pull = turned_part(200, 0); drawn = [turned_part(200, u) / even_pull for u in uneven]
one_more = {n: turned_part(2 * n + 1, 1 / (2 * n + 1)) / turned_part(2 * n, 0) - 1 for n in (10, 40, 160)}
check("M4 the strands of 3.3.3.4.30 meet it only nearly", np.allclose(drawn, np.sqrt(1 - np.array(uneven) ** 2), atol=1e-6) and all(abs(v * 2 * n - 1) < .06 for n, v in one_more.items()), "200 strands in two cells at one and the same turn: with a tenth, a quarter, a half, three quarters or nine tenths of the unevenness there can be, what comes over is " + ", ".join(f"{d:.3f}" for d in drawn[1:]) + f" of what it is when they stand evenly, a quarter circle. One strand more in a cell of 10, 40 or 160 draws {one_more[10]:.4f}, {one_more[40]:.4f} or {one_more[160]:.4f} more")

# M5: axiom 3c on the turn for two. Turned the other way round, two crowds move apart; a straight pull has a floor between nought and four
def gap_of_crowds(strands, strength, rate, angle, ticks):
    """Two even cells of 3.3.3.4.30: the gap between their average hands. A strength below nought turns each two strands the other way."""
    n = np.arange(strands + 1); hop = np.sqrt(n[1:] * (strands - n[:-1])); values, vectors = np.linalg.eigh(np.diag(hop, 1) + np.diag(hop, -1)); step = (vectors * np.exp(.5j * np.arcsin(abs(strength) / (2 * rate)) * values)) @ vectors.T
    turn = np.exp(-1j * np.sign(strength) * rate / strands * (n * (n - 1) + (strands - n) * (strands - n - 1))); record, seen = start(strands, .5, angle), []
    for _ in range(ticks + 1): seen.append(np.angle((record[:-1].conj() * hop * record[1:]).sum())); record = turn * (step @ record)
    return np.array(seen)
def straight_pull(strength, ticks=60):
    """The gap on a clock pulled straight: how far it gets, and the least of what is kept."""
    before = now = .1; most = least = 0
    for _ in range(ticks): before, now = now, 2 * now - before - strength * now; most = max(most, abs(now)); least = min(least, before ** 2 + now ** 2 - (2 - strength) * before * now)
    return most, least
together, other_way, half_turn = gap_of_crowds(800, .04, .7, .1, 40), gap_of_crowds(800, -.04, .7, .1, 40), gap_of_crowds(800, -.04, .7, np.pi - .1, 40)
line = {s: straight_pull(s) for s in (-.04, .04, 2, 3.9, 4.1)}
check("M5 a floor picks the side, near no gap", np.abs(together).max() < .11 and np.abs(other_way).max() > 2 and (np.pi - np.abs(half_turn)).max() < .15 and all((line[s][0] < 1) == (0 <= s <= 4) and (line[s][1] > -1e-12) == (0 <= s <= 4) for s in line), f"800 strands in two cells, a tenth of a radian apart, strength 0.04, 40 ticks: turned one way the gap stays within {np.abs(together).max():.2f}, turned the other way it gets to {np.abs(other_way).max():.2f}, and there half a turn apart is where it stays, within {(np.pi - np.abs(half_turn)).max():.2f}. A straight pull of strength 0.04, 2 or 3.9 keeps a gap small and has a floor; at -0.04 and 4.1 the gap runs away and there is none")

data = {"passes": sum(results.values()), "checks": results, "M4": {"uneven": uneven, "drawn": [round(d, 6) for d in drawn], "one_more": {n: round(v, 6) for n, v in one_more.items()}}}
if __name__ == "__main__":
    json.dump(data, open(os.path.join(here, "results.json"), "w"), indent=1)
    print(f"{sum(results.values())} of {len(results)} pass"); raise SystemExit(0 if all(results.values()) else 1)
