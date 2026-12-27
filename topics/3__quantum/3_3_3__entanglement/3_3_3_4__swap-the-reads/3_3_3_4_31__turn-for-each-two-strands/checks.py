"""3.3.3.4.31: do the axioms give two strands in one cell a turn? P1 to P3 are exact, in whole numbers; the runs of many strands are floats."""
import itertools, json, os
from math import lgamma
import numpy as np
here = os.path.dirname(os.path.abspath(__file__)); results = {}


def check(name, ok, words):
    results[name] = bool(ok); __name__ == "__main__" and print(("PASS  " if ok else "FAIL  ") + name + ": " + words)


# P1: every rule on a dial of five marks, for nought to four strands
dial, most = 5, 4
one_turn, pair_picks, only_runs = 0, [], []
for m in itertools.product(range(dial), repeat=most + 1):
    two = {(m[n + 2] - 2 * m[n + 1] + m[n]) % dial for n in range(most - 1)}; same = len(two) == 1; one_turn += same
    pair_picks.append(same == any(all((m[a + b] + m[0] - m[a] - m[b] - a * b * w) % dial == 0 for a in range(most + 1) for b in range(most + 1 - a)) for w in range(dial)))
    only_runs.append(same == all(any(all((m[a + by] - m[a] - once - a * each) % dial == 0 for a in range(most + 1 - by)) for once in range(dial) for each in range(dial)) for by in range(1, most)))
check("P1 one turn for all, pair picks and own motion are one demand", all(pair_picks) and all(only_runs) and one_turn == dial ** 3, f"of the {dial ** (most + 1)} rules on a dial of five marks for nought to four strands, {one_turn} give each two strands one turn, and they are the ones that add it for each pair pick, and the ones where strands standing by only run the zero")

# P2: a meeting only multiplies. Strands with two parts, on dial k: turn each strand, and the record of any crowd turns by the product, with nothing left for two
def lifted_record(strands, k):
    record = np.array([1], dtype=object)
    for s in strands: record = np.kron(record, np.array([1, k * s[0], k * s[1]], dtype=object))
    return record
turn = np.array([[3, -4], [4, 3]], dtype=object); lone = np.array([[1, 0, 0], [0, 3, -4], [0, 4, 3]], dtype=object); rng = np.random.default_rng(8); met = []
for k in (1, 2, 3):
    for crowd in (1, 2, 3):
        strands = [np.array([int(x) for x in rng.integers(-5, 6, 2)], dtype=object) for _ in range(crowd)]; whole = np.array([[1]], dtype=object)
        for _ in range(crowd): whole = np.kron(whole, lone)
        met.append((lifted_record([turn @ s for s in strands], k) == whole @ lifted_record(strands, k)).all())
check("P2 a meeting adds no turn", all(met), "one, two and three strands on dials 1 to 3: turn each strand, and every corner of the record turns by its own strands' turns multiplied, exactly")

# P3: one mark for each item of the record
def items(k, strands):
    have = 0
    for _ in range(strands): have = have + 1 + k * have
    return have
def bends(rule, n=7): return [rule(j + 2) - 2 * rule(j + 1) + rule(j) for j in range(n)]
corners = all(items(k, n) == sum(k ** (len(c) - 1) for size in range(1, n + 1) for c in itertools.combinations(range(n), size)) for k in range(4) for n in range(8))
check("P3 a turn for each item grows", corners and bends(lambda n: items(1, n)) == [2 ** j for j in range(7)] and bends(lambda n: items(0, n)) == [0] * 7 and bends(lambda n: n * (n - 1) // 2) == [1] * 7, "on dial 1 the turn for two is 1, 2, 4, 8 and so on with who stands by; on dial 0 there is none; one turn for each pair gives 1 throughout")


# Many strands in two cells, as on 3.3.3.4.30: a page says how many stand in the second cell, and a tick turns the page by what both cells' counts give
def start(strands, angle):
    n = np.arange(strands + 1); return np.exp(.5 * np.array([lgamma(strands + 1) - lgamma(k + 1) - lgamma(strands - k + 1) - strands * np.log(2) for k in n])) * np.exp(1j * angle * n)
def exchange(strands, go):
    n = np.arange(strands); hop = np.sqrt((n + 1) * (strands - n)); values, vectors = np.linalg.eigh(np.diag(hop, 1) + np.diag(hop, -1)); return (vectors * np.exp(1j * np.arcsin(go) * values)) @ vectors.T, hop
def run(strands, marks, ticks, angle, go, by=(0, 0)):
    """The average hand between the cells at each tick. by: strands standing by in the two cells, which only the turns see."""
    step, hop = exchange(strands, go); turns = np.array([np.exp(-1j * (marks(strands - n + by[0]) + marks(n + by[1]))) for n in range(strands + 1)]); record = start(strands, angle); hands = []
    for _ in range(ticks + 1): hands.append((record[:-1].conj() * record[1:] * hop).sum() / (strands / 2)); record = turns * (step @ record)
    return np.array(hands)
def net(pull, ticks, angle):
    rate, out = 0, [angle]
    for _ in range(ticks): rate -= 2 * pull * np.sin(out[-1]); out.append(out[-1] + rate)
    return np.array(out)
strands, ticks = 320, 60; each = 2 / strands; pull = .02; go = np.sin(.5 * np.arcsin(pull)); middle = strands // 2
pairs = lambda n: each * n * (n - 1) / 2
alone = lambda n: .3 * n
record_items = lambda n: each * 2. ** (n - middle)  # dial 1, scaled so that in the middle one more strand changes the rate as much as with pairs
off = lambda hands: float(np.abs(np.angle(np.exp(1j * (np.angle(hands) - net(pull, ticks, 1.))))).max())
late = lambda hands: float(np.abs(hands[-20:]).mean())
runs = {name: run(strands, rule, ticks, 1., go) for name, rule in (("pairs", pairs), ("alone", alone), ("items", record_items))}

# P4: which rule gives the clock net?
check("P4 of the three, only a turn for each pair gives the clock net", off(runs["pairs"]) < .3 and late(runs["pairs"]) > .7 and off(runs["alone"]) > 1 and late(runs["items"]) < .5 * late(runs["pairs"]) and off(runs["items"]) > 1, f"320 strands in two cells, 60 ticks: with a turn for each pair the average hand is off the clock net by at most {off(runs['pairs']):.2f} of a radian and is {late(runs['pairs']):.2f} long over the last twenty. With a turn for each strand alone it is off by {off(runs['alone']):.2f}. With a turn for each item of the record it is off by {off(runs['items']):.2f}, and only {late(runs['items']):.2f} long")

# P5: own motion. The same strands standing by in both cells
seen = {name: max(float(np.abs(run(60, rule, 40, 1., go, (by, by)) - run(60, rule, 40, 1., go)).max()) for by in (1, 5, 30)) for name, rule in (("pairs", lambda n: n * (n - 1) / 60), ("alone", alone), ("items", lambda n: 2. ** (n - 30) / 30))}
check("P5 strands standing by in both cells don't show", seen["pairs"] < 1e-9 and seen["alone"] < 1e-9 and seen["items"] > .1, f"60 strands that move, and 1, 5 or 30 more in each cell that only stand by: with a turn for each pair the average hand is the same at every tick, to {seen['pairs']:.0e}; with a turn for each item it differs by {seen['items']:.2f}")

# P6: strands standing by in one cell set its clock going, with a turn for each pair and not without
moving = lambda rule, by: np.angle(run(200, rule, 1, 0., 0., (0, by))[1])
rates = [float(moving(lambda n: .001 * n * (n - 1) / 2, by)) for by in (0, 10, 20, 40)]; still = [float(moving(alone, by)) for by in (0, 10, 20, 40)]
check("P6 strands standing by in one cell set its clock going", np.allclose(np.diff(rates), [-.01, -.01, -.02], atol=1e-4) and np.allclose(still, still[0], atol=1e-9), "nothing moves between the cells, and 0, 10, 20 or 40 strands stand by in one: with a turn for each pair the gap runs by that many turns a tick; without one it doesn't run at all")

data = {"passes": sum(results.values()), "checks": results, "P4": {name: [round(off(h), 3), round(late(h), 3)] for name, h in runs.items()}}
if __name__ == "__main__":
    json.dump(data, open(os.path.join(here, "results.json"), "w"), indent=1)
    print(f"{sum(results.values())} of {len(results)} pass"); raise SystemExit(0 if all(results.values()) else 1)
