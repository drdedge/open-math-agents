# Six central-section neighborhoods from the cone and facet masses

All 42 historical planar normal configurations and all nine additional tree-142 controls are excluded as the specified normal projections of a ten-facet solid centered at its uniform volume centroid. This permits arbitrary perpendicular components of all ten normals. The earlier half-area theorem covered 40 historical controls and five additional tree-142 controls. The six fixtures below pass its half-area condition in every direction. [Earlier central-section result](../ten-142/README.md)

| Input configuration | Source slacks | Gram row besides row 0 | Radius |
|---|---|---:|---:|
| Historical 431 | 0 | 6 | 1/3000 |
| Historical 432 | All ten | 3 | 1/300 |
| Alternative 142, orders 8973, 8976, 9873 and 9876 | 0 | 6 | 1/1000 |

The 432 input is identical to the strict 432 fixture with the earlier radius 1/1000. The four alternative 142 polygons are the files in the earlier study's `widearea` directory. Their names identify the bottom-four projections for their respective controls. These are exclusions of neighborhoods of particular normal projections. They leave other configurations of the same orders open.

## Two equivalent ways to apply the interval check

Normalize the planar input so its root is (1,0). For the listed pivot, write its coordinates as (a,b). First, if the planar coordinates of all ten normals in a central section each differ from the corresponding inputs by at most the displayed radius ρ in both coordinates, the three-dimensional perpendicular components can be arbitrary. This follows from the checker covering coordinate errors ρ and (1+|a|)ρ/|b| respectively. The latter is at least ρ in every case.

Alternatively, normalize the three-dimensional polar Gram matrix to G₀₀=1. The same exclusion holds if row 0 and the pivot row are each within ρ, entrywise, of their nominal planar Gram rows. These two rows specify a central section parameterized by the root normal and the difference of the pivot normal and a times the root normal, divided by b. No other Gram entries are required.

At each certified intersection of section lines, the facet slack is at most three times its mean on each incident facet by planar centroid asymmetry. Applying the same inequality to the complementary slack gives the second bound used by the checker. All chosen source barycentric rows share the centered cone masses. Perturbations weaken the positive linear combination in the appropriate direction, and the remaining rational residual is bounded above by maximizing over each capped simplex. [Derivation and interval formulas](../ten-physical-mass/strict/README.md)

Run `python -IB replay.py` with standard Python 3. It replays the earlier 40+5 half-area results and verifies the six new interval duals from the actual input normals. [Verified output](REPLAY.txt)
