"""3.3.3.4.35: a log of events with one party, two or three, and two clocks read since they last met. Whole numbers only; E4 and E5 go through every pull, counting by threes."""
import itertools, json, os, random

HERE = os.path.dirname(os.path.abspath(__file__))
out, results = [], {}


def check(name, ok, note):
    results[name] = bool(ok)
    out.append(f"{'PASS' if ok else 'MISS'}  {name}: {note}")


# E1, E2: random logs. An event has one to three parties; its parents are the last events of those who take part.
def random_log(seed, people=4, events=14):
    pick, last, log = random.Random(seed), {}, []
    for e in range(events):
        parties = tuple(sorted(pick.sample(range(people), pick.choice((1, 1, 2, 2, 3)))))
        log.append((parties, sorted({last[p] for p in parties if p in last}), pick.randrange(1, 5)))
        for p in parties: last[p] = e
    return log


def write(log, seed, bent):
    pick, waiting, written, order = random.Random(seed), set(range(len(log))), {}, []
    while waiting:
        e = pick.choice(sorted(w for w in waiting if all(p in written for p in log[w][1])))
        read = [written[p] for p in log[e][1]]
        written[e] = (log[e][2] + sum(v * v for v in read) % 101) if bent else log[e][2] + sum(read); order.append(e); waiting.remove(e)
    return written, order


def view(log, order, who): return [e for e in order if who in log[e][0]]
same, orders, views = True, 0, True
for seed in range(60):
    log = random_log(seed); runs = [write(log, s, bent=True) for s in range(12)]
    same &= all(w == runs[0][0] for w, _ in runs); orders += len({tuple(o) for _, o in runs}); views &= all(view(log, o, who) == view(log, runs[0][1], who) for _, o in runs for who in range(4))
check("E1 one history, any parties", same and orders > 400, f"60 random logs with a bent rule, written in {orders} different orders: the same history each time")
loose = [(p, [q for q in parents if q % 3], s) for p, parents, s in random_log(1)]
torn = {tuple(view(loose, write(loose, s, True)[1], 0)) for s in range(40)}
check("E2 everyone's view", views and len(torn) > 1, f"what each went through comes in one order in all of them; take away some of the links from one step to the next, and one view comes in {len(torn)} orders")

# E3: two clocks that meet three times, one tick of travel at three fifths of light speed showing four for five.
A, B = {"first": 0, "second": 10, "third": 18}, {"first": 0, "second": 8, "third": 18}
READ = ("before", "now", "left", "right")
def behind(m, near0, i, j): return m == "first" or (i == near0 and j in {"second": ("before", "now"), "third": ("now",)}[m])
def since(x, y, here, there, near0):
    T = {}
    for i in range(4):
        for j in range(4):
            m = [m for m in ("first", "second", "third") if behind(m, READ[near0], READ[i], READ[j])][-1]; T[i, j] = (x[i] - here[m]) - (y[j] - there[m])
    return T
def ties(T): return sorted({(i, j) for i in range(4) for j in range(4) for a in range(4) for b in range(4) if a != i and b != j and T[i, j] + T[a, b] != T[i, b] + T[a, j]})
step = B["second"] - A["second"]
plain = lambda x, y: {(i, j): x[i] - y[j] for i in range(4) for j in range(4)}
one, none = True, True
for near0 in (1, 2, 3):
    for x, y in itertools.product(itertools.product((18, 19, 21), repeat=4), itertools.product((18, 20), repeat=4)):
        T, S = since(x, y, A, B, near0), plain(x, y); off = {k: T[k] - S[k] for k in T if T[k] != S[k]}
        one &= off == {(near0, 0): step}; none &= since(x, y, A, A, near0) == S
check("E3 clocks that meet share a step", one and none, f"counts at the three meetings 0 and 0, 10 and 8, 18 and 18: read since they last met, one entry is {abs(step)} ticks off and no other; clocks that agree at each meeting share nothing")

# E4, E5: every pull on two gaps, counting by threes. The far clock's readings enter with a minus.
N = 3
PULLS = list(itertools.product(range(N), repeat=9))
FLAT = {tuple((q + n * d + m * e) % N for d in range(N) for e in range(N)) for q in range(N) for n in range(N) for m in range(N)}
def tick(p, w): return (2 * w[1] - w[0] + p[(w[2] - w[1]) % N * N + (w[3] - w[1]) % N]) % N
def far(p, w): return -tick(p, [-v for v in w]) % N
left = PULLS
for near0 in (1, 2, 3):
    for x in itertools.product(range(N), repeat=2):
        T = since((0, 0) + x, (0, 0, 0, 0), {m: 0 for m in A}, {"first": 0, "second": 1, "third": 0}, near0)
        left = [p for p in left if far(p, [tick(p, [T[i, j] for i in range(4)]) for j in range(4)]) == tick(p, [far(p, [T[i, j] for j in range(4)]) for i in range(4)])]
check("E4 if both tick page by page", set(left) == FLAT, f"of all {len(PULLS)} pulls, {len(left)} hide their order on readings since the last meeting, and they are the {len(FLAT)} straight ones")
def one_number(p, i0): return all(tick(p, [v + (i == i0) for i, v in enumerate(x)]) == (tick(p, x) + 1) % N for x in itertools.product(range(N), repeat=4))
each = [sum(one_number(p, i0) for p in PULLS) for i0 in (1, 2, 3)]
check("E5 a tick is one number", min(each) > 0 and not any(all(one_number(p, i0) for i0 in (1, 2, 3)) for p in PULLS), f"for one place of the tie {each[0]}, {each[1]} and {each[2]} pulls would do, for all three places none does")

# E6: the action behind two readings, each event once.
def behind_own(e, i): return i in {0: (0, 1), 1: (1,), 2: (2,), 3: (3,)}[e]
fits = True
for near0 in (1, 2, 3):
    for x, y in itertools.product(itertools.product((-2, 0, 5), repeat=4), itertools.product((-1, 4), repeat=4)):
        log = [(a, {i for i in range(4) if behind_own(k, i)}, set()) for k, a in enumerate((x[0], x[1] - x[0], x[2], x[3]))]
        log += [(a, set(), {j for j in range(4) if behind_own(k, j)}) for k, a in enumerate((y[0] + 1, y[1] - y[0] - 1, y[2], y[3]))]
        log += [(-1, {near0}, {0, 1}), (1, {near0}, {1})]
        joint = {(i, j): sum(a for a, here, there in log if i in here or j in there) for i in range(4) for j in range(4)}
        fits &= joint == {(i, j): x[i] + y[j] + ((i, j) == (near0, 0)) for i in range(4) for j in range(4)}
twice = {(i, j): sum(a for a, here, _ in log if i in here) + sum(a for a, _, there in log if j in there) for i in range(4) for j in range(4)}
check("E6 a shared event's action", fits and not ties(twice), "ten events, two of them shared with one step of action each and opposite signs: added up once, one entry is a step more and no other; counted twice, there is no such entry")

# E7: shared events of one sign only, each behind one of the readings now, left, right on either side.
left = PULLS
for near0, far0 in itertools.product((1, 2, 3), repeat=2):
    for x in itertools.product(range(N), repeat=2):
        for y in itertools.product(range(N), repeat=2):
            T = {(i, j): ((0, 0) + x)[i] + ((0, 0) + y)[j] - ((i, j) == (near0, far0)) for i in range(4) for j in range(4)}
            left = [p for p in left if tick(p, [tick(p, [T[i, j] for i in range(4)]) for j in range(4)]) == tick(p, [tick(p, [T[i, j] for j in range(4)]) for i in range(4)])]
check("E7 shared actions of one sign", set(left) == FLAT, f"of all {len(PULLS)} pulls, {len(left)} hide their order when both tick page by page, the straight ones again")

out.append(f"{sum(results.values())}/{len(results)} pass")
if __name__ == "__main__":
    print("\n".join(out))
    json.dump(results, open(os.path.join(HERE, "results.json"), "w"), indent=1)
