"""Check relaxed realizations for every canonical blocker tree left by the certificates."""

from fractions import Fraction
import json
from pathlib import Path

from check_trees import canonical_shape, shapes
from lift_check import (
    HEIGHTS, PARENTS, XY, dot, primal_vertices, stable_faces, verify_polar_relaxation,
    volume_centroid,
)

WITNESSES = (
    (
        (0, 0, 1, 2, 3, 5, 6),
        (
            (1000000000, 0, 0),
            (660189271, 473644695, 0),
            (435849082, -495867482, 1000),
            (211510455, 625390212, 212),
            (-55920190, -432246542, -26),
            (-156575925, 513056439, 678),
            (-346376087, 264552564, -1000),
            (-353977197, 10595162, 27),
        ),
        10**9,
    ),
    (
        PARENTS,
        tuple((x, y, z) for (x, y), z in zip(XY, HEIGHTS, strict=True)),
        10**6,
    ),
    (
        (0, 1, 2, 3, 4, 5, 6),
        (
            (1000000000, 0, 0),
            (609558012, 487849303, 0),
            (133564086, 594744875, 1000),
            (-168824518, 490710629, 484),
            (-341524362, 280254111, 1000),
            (-372697596, 50587664, -924),
            (-292715997, -129791858, 726),
            (-115109463, -221916865, -397),
        ),
        10**9,
    ),
)


def main():
    path = Path(__file__).with_name("tree_certificates.json")
    excluded = {canonical_shape(entry["parents"]) for entry in json.loads(path.read_text())}
    remaining = shapes(8) - excluded
    assert remaining == {canonical_shape(parents) for parents, _, _ in WITNESSES}

    for parents, raw, denominator in WITNESSES:
        normals = [
            (Fraction(x, denominator), Fraction(y, denominator), Fraction(10**4 * z, denominator))
            for x, y, z in raw
        ]
        facets, physical = verify_polar_relaxation(normals, parents)
        assert stable_faces(physical) == [0]
        primal = primal_vertices(normals)
        assert set(primal) == facets
        centroid = volume_centroid(primal)
        centered = [
            tuple(x / (1 - dot(a, centroid)) for x in b)
            for a, b in zip(normals, physical, strict=True)
        ]
        stable = stable_faces(centered)
        assert len(stable) > 1
        print(f"Tree {parents} passes the relaxation; stable at true centroid: {stable}")


if __name__ == "__main__":
    main()
