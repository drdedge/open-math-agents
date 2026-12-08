# Additional parallel-class exclusions at arbitrary angles

The [two-height section comparison](../direction-partitions/README.md) also excludes the parallel classes with masks (1,2,24,36) and (1,4,24,34) on the thirteen-face half-turn path. Orbit i corresponds to bit 2ⁱ⁻¹. In both certificates the horizontal normals of orbits 4 and 5 are parallel. In the first, those of orbits 3 and 6 are also parallel. In the second, those of orbits 2 and 6 are parallel. The remaining directions can be arbitrary.

Each certificate subdivides the allowed inclination boxes and compares 64 positive and 64 negative height slabs over the full axial band. The earlier computation used 32 height slabs on each side. A certificate also applies if two of its classes coincide. With the [previously certified entries](../direction-partitions/covers.json), the union covers **47/90** three-direction partitions and **6/65** four-direction partitions. Only complete interval covers enter the union.

Run `python -IB replay.py` to regenerate the exact bounds for the two additions and to count the union. The earlier entries have their own independent replay in the parent link. [Exact output](REPLAY.txt)
