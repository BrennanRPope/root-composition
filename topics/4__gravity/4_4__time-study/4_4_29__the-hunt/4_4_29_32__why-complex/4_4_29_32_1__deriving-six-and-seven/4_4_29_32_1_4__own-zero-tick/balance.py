"""Round 25: could a box's size come from a balance between its walls and its contents? The contents push outward:
their lowest rest rate falls as c / size (round 24). The walls cost something that grows with their number of cells:
on a line always two cells, in three directions about a * size^2. With a wall cost sigma per cell (in the contents'
units), the total c / s + sigma * a * s^2 is least at s* = (c / (2 sigma a))^(1/3). The theory supplies c and a; it
does not supply sigma, because the turn field's kept quantity and the contents' are separate and nothing converts one
into the other. This prints c and a for the sphere, s* for a few sigma, and the sigma that s* = 1e22 cells would need."""
import sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from shapes import cells, ladder


def wall_cells(shape, s):
    inside = set(cells(shape, s))
    near = set()
    for (i, j, k) in inside:
        for d in ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)):
            c = (i + d[0], j + d[1], k + d[2])
            if c not in inside:
                near.add(c)
    return len(near)


if __name__ == "__main__":
    print("line: the wall is two cells at any size, so c / N + 2 sigma has no least value: the box grows without end")
    print("sphere: size, contents' lowest rate x size (c), wall cells / size^2 (a)")
    for s in (8, 12, 16, 20):
        m, r = ladder("sphere", s, n=1)
        print(f"  {s:3d}   c = {r[0] * s:.4f}   a = {wall_cells('sphere', s) / s ** 2:.3f}")
    c = ladder("sphere", 20, n=1)[1][0] * 20
    a = wall_cells("sphere", 20) / 20 ** 2
    print("wall cost sigma per cell  ->  size of least total s* (cells)")
    for sigma in (1.0, 1e-3, 1e-6):
        print(f"  {sigma:8.0e}   {(c / (2 * sigma * a)) ** (1 / 3):10.3f}")
    print(f"for s* = 1e22 cells, sigma would have to be {c / (2 * a * 1e66):.1e}: a tuned number, not one the theory gives")
