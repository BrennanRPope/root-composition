"""Round 28: Koide's relation as an open target. Observed charged-lepton masses (Particle Data Group, MeV; read through
QED: Penning-trap cyclotron frequencies, muonium spectroscopy, threshold production of tau pairs). Prints Koide's Q,
the amplitude r and phase delta of the form sqrt(m_k) = mu (1 + r cos(delta + 2 pi k / 3)) that fits them, and the
mass ratios that the same form gives with r = sqrt(2) at the phases whole turns allow (multiples of 30 degrees)."""
import numpy as np

ME, MMU, MTAU = 0.51099895, 105.6583755, 1776.86

if __name__ == "__main__":
    s = np.sqrt([ME, MMU, MTAU])
    print(f"observed: mu/e = {MMU / ME:.2f}, tau/e = {MTAU / ME:.1f}")
    print(f"Koide Q = {(ME + MMU + MTAU) / s.sum() ** 2:.6f} (2/3 = 0.666667)")
    mu = s.mean(); c = s / mu - 1
    r = np.sqrt(2 * np.mean(c ** 2))
    d = np.linspace(0, 2 * np.pi / 3, 200001)
    err = [np.abs(np.sort(1 + r * np.cos(x + 2 * np.pi * np.arange(3) / 3)) - np.sort(s / mu)).sum() for x in d]
    delta = d[int(np.argmin(err))]
    print(f"fitted form: r = {r:.5f} (sqrt 2 = 1.41421), delta = {delta:.5f} rad = {np.degrees(delta):.3f} degrees"
          f" (the same as {120 - np.degrees(delta):.3f} degrees with the labels k turned; nearest multiples of 30"
          f" degrees: 90 and 120)")
    print("with r = sqrt 2 and delta a multiple of 30 degrees (whole turns): the three masses over the lightest")
    for deg in (0, 30, 60, 90):
        v = np.sort((1 + np.sqrt(2) * np.cos(np.radians(deg) + 2 * np.pi * np.arange(3) / 3)) ** 2)
        print(f"  delta = {deg:3d} degrees:  " + ("lightest is massless" if v[0] < 1e-12 else
                                                 " : ".join(f"{x / v[0]:.2f}" for x in v)))
