"""Friction check for 6.2.9.3.1. Is the freeze made by hidden
damping in the code? Runs with no loss (gamma = 0): the cost kept step by step, with and without particles; the
particle count is only read; a pushed particle's motion traced as it spreads; then the run reversed. About a minute."""
import hashlib, json, sys, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from momentum import cost, pair, charges, toward, relax, DT  # noqa: E402
from particles import pull  # noqa: E402

L = 225


def leap(th, w, n, every=1, probe=None):
    """Leapfrog with no loss (the same step as momentum.run at gamma = 0); probe(k, th, w) every `every` steps."""
    for k in range(n):
        w = w + 0.5 * DT * pull(th)
        th = th + DT * w
        w = w + 0.5 * DT * pull(th)
        if probe is not None and (k + 1) % every == 0:
            probe(k + 1, th, w)
    return th, w


def drift_run(th, w, n):
    c0 = cost(th, w)
    cs = []
    th, w = leap(th, w, n, 1, lambda k, a, b: cs.append(cost(a, b)))
    cs = np.array(cs)
    return {'cost0': c0, 'max_rel_drift': float(np.abs(cs - c0).max() / c0),
            'end_rel_drift': float(abs(cs[-1] - c0) / c0)}, th, w


def plus_x(th):
    q = np.argwhere(charges(th) == 1)
    return float(q[0][0]) if len(q) else None


def near(th, w, R=8):
    """Share of the motion cost within R cells of either particle."""
    q = np.argwhere(charges(th) != 0)
    if not len(q):
        return 0.0
    x = np.arange(L)
    X, Y = np.meshgrid(x, x, indexing='ij')
    m = np.zeros_like(th, bool)
    for a, b in q:
        dx = np.minimum(abs(X - a), L - abs(X - a)); dy = np.minimum(abs(Y - b), L - abs(Y - b))
        m |= dx ** 2 + dy ** 2 <= R * R
    e = 0.5 * w ** 2
    return float(e[m].sum() / e.sum())


if __name__ == '__main__':
    out = {}
    rng = np.random.default_rng(7)
    # E1 no particles: long smooth waves on a calm net
    x = np.arange(L)
    X, Y = np.meshgrid(x, x, indexing='ij')
    th = sum(0.3 * np.sin(2 * np.pi * (i * X + j * Y) / L + rng.uniform(0, 6.3)) for i in range(1, 4) for j in range(1, 4))
    assert not charges(th).any()
    out['clean'], _, _ = drift_run(th, np.zeros_like(th), 3000)
    # E2 with particles: a released pair 20 apart (never meets), and the boiling net
    th = pair(L, 1, 20)
    out['pair20'], th2, _ = drift_run(th, np.zeros_like(th), 3000)
    out['pair20']['plus_x'] = [plus_x(th), plus_x(th2)]
    # the same run at half the step: a step-size error shrinks four times, a leak would not
    import momentum, particles  # noqa: E401
    global DT
    DT = DT / 2
    out['pair20_half_step'], _, _ = drift_run(th, np.zeros_like(th), 6000)
    DT = DT * 2
    thg = rng.uniform(-np.pi, np.pi, (L, L))
    out['gas'], _, _ = drift_run(thg, np.zeros_like(thg), 3000)
    # E3 the particle count is only read
    h = hashlib.sha256(th2.tobytes()).hexdigest(); charges(th2); out['count_read_only'] = h == hashlib.sha256(th2.tobytes()).hexdigest()
    # E4 a push, traced: where the particle is, and how much of the motion sits near the particles
    th0 = pair(L, 1, 60); w0 = toward(L, 60, 0.8)
    trace = []
    probe = lambda k, a, b: trace.append([round(k * DT), plus_x(a), near(a, b), cost(a, b)])
    probe(0, th0, w0)
    th1, w1 = leap(th0, w0, 1500, 100, probe)
    out['push'] = trace
    # E5 run it backwards: flip every rate and run the same number of steps
    back = []
    probe2 = lambda k, a, b: back.append([round(k * DT), plus_x(a), near(a, b)])
    thb, wb = leap(th1, -w1, 1500, 100, probe2)
    out['reverse'] = {'trace': back, 'max_theta_error': float(np.abs(thb - th0).max()),
                      'max_rate_error': float(np.abs(-wb - w0).max()),
                      'start_x': plus_x(th0), 'end_x': plus_x(thb)}
    json.dump(out, open('friction_results.json', 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k not in ('push', 'reverse')}, indent=1))
    print('push', out['push']); print('reverse', {k: v for k, v in out['reverse'].items()})
