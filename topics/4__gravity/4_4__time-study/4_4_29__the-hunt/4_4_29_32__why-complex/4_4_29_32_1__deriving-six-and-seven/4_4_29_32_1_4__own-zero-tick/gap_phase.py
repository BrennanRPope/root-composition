"""Round 29: the gap around an edge of tetrahedra as a phase. Five regular tetrahedra around an edge leave a gap theta
= 360 degrees - 5 arccos(1/3). Prints theta, and the masses that Koide's form sqrt(m_k) ~ 1 + sqrt(2) cos(delta + 2 pi
k / 3) gives (over the lightest) for the phases the gap supplies on its own: the gap, half of it (a spinor turns by
half), a third of it (one hop of a loop of three) and twice it; then the observed leptons' phase (round 28)."""
import numpy as np

THETA = 2 * np.pi - 5 * np.arccos(1 / 3)


def ratios(d):
    v = np.sort((1 + np.sqrt(2) * np.cos(d + 2 * np.pi * np.arange(3) / 3)) ** 2)
    return v / v[0]


if __name__ == "__main__":
    print(f"gap theta = {np.degrees(THETA):.4f} degrees")
    for name, d in (("theta", THETA), ("theta / 2", THETA / 2), ("theta / 3", THETA / 3), ("2 theta", 2 * THETA),
                    ("observed leptons (round 28)", np.radians(12.7332))):
        r = ratios(d)
        print(f"  {name:28s} delta = {np.degrees(d):7.3f} degrees:  1 : {r[1]:.4g} : {r[2]:.4g}")
