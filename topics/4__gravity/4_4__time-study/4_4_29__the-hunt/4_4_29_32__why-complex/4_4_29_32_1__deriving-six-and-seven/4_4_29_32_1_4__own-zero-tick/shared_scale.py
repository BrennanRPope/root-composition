"""Round 84: one shared scale, run as fixed in the README before computing. The three leptons' measured masses run to
a shared scale mu at first order in the electric coupling, the coupling itself run by the leptons lighter than mu;
the running masses' muon-to-electron ratio is compared with the rule's (Koide's two thirds, phase two ninths) for mu
from a thousandth of an MeV to about the Planck energy."""
import math

ME, MMU, MTAU, DTAU = 0.51099895000, 105.6583755, 1776.93, 0.09
A0 = 1 / 137.035999084


def clean(d=2 / 9):
    m = sorted((1 + math.sqrt(2) * math.cos(d + 2 * math.pi * n / 3)) ** 2 for n in range(3))
    return m[1] / m[0], m[2] / m[0]


def alpha(mu):
    return A0 / (1 - A0 / (3 * math.pi) * sum(math.log(mu ** 2 / m ** 2) for m in (ME, MMU, MTAU) if mu > m))


def running(M, mu):
    a = alpha(mu)
    return M * (1 - a / math.pi * (1 + 0.75 * math.log(mu ** 2 / M ** 2)))


rule_mu, rule_tau = clean()
print("== S: the running masses' ratio at a shared scale against the rule's %.5f ==" % rule_mu)
best = None
for k in range(-3, 23):
    mu = 10.0 ** k
    r = running(MMU, mu) / running(ME, mu)
    off = 1e6 * (rule_mu / r - 1)
    if best is None or abs(off) < abs(best[1]):
        best = (mu, off)
    if k % 3 == 0 or k == 22:
        print("  mu = 1e%+03d MeV: coupling 1/%.2f; running ratio %.4f; rule off by %+.0f per million" % (k, 1 / alpha(mu), r, off))
print("  closest: mu = %.0e MeV, off by %+.0f per million (needed within 1) -> %s"
      % (best[0], best[1], "passes" if abs(best[1]) <= 1 else "FAILS: no shared scale works; kept as a bound"))
print("\n== L: a length from the balance ==")
print("  round 81's radius, (count pi / (8 pi tension))^(1/3) grid cells, needs the tension in physical units;"
      " the theory fixes the wall mass only as a proposal with no value -> FAILS: no length without a number put in")
