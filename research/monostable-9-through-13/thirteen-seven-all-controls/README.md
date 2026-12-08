# Seven-vertex cutting planes, partial checkpoint

Every one of the 630 admissible seven-vertex sign chambers on deletion controls (0,1) through (0,6) and (9,10) has at least two strictly stable faces for cuts retaining all thirteen facets. The disjoint stages are 204 retained-hull, 413 shallow cone, three deep cone and ten nested cone certificates. The full seven-vertex census has 8,422 families across 91 controls.

The frozen 38,006-family aggregate includes all 204 hull hits and all 98 seven-vertex families on (9,10), of which 26 are hull hits. The overlap is therefore 204 + 98 − 26 = 276. This fixed batch adds **354** distinct exclusions and raises the aggregate to **38,360**. [Independent audit](AUDIT.txt)

## Exact verification

Run `python -IBS run.py` from this directory to regenerate every row in the seven fixed ledgers. The default is two workers. For one pair use `python -IBS run.py --verify 0 1 7`. The rows contain mask, crossing-edge count, first successful stage, visited simplices and initial cells. Numbered stages 1 through 4 are hull, shallow cone, deep cone and nested cone. The proof uses the same cap, projection, blocker and subdivision bounds as the complete six-vertex census. It explicitly constructs seven-vertex rays, recovers the strictly removed set from a witness and compares the admissible masks and inherited hull counts against the original per-control census. The fixed-batch replay also regenerates the older (9,10) result from its cone geometry. [Proof method](../thirteen-six-all-controls/README.md) · [Independent replays of (0,1)](SEVEN-REPLAY-00-01.txt) and [(0,2)](SEVEN-REPLAY.txt)

Run `python -IBS audit_batch.py` for a separate geometric check. It sums the exact removed-cap volume and three first moments, integrates the retained solid independently using its face polygons, and checks the sum against the original body at the strictly interior representative of every chamber. It verifies the ordered mask lists, both frozen per-control count sources, the disjoint stage totals and the overlap arithmetic.

## Continuing the seven-vertex census

Run `python -IBS run.py --resume-dir /tmp/seven-vertex-continuation --workers 2` to seed a separate working directory with the fixed ledgers and classify the remaining controls. Repeating this command resumes from the last complete pair. Add `--status` to inspect progress. A coordinator lock and atomic pair writes protect concurrent starts and interrupted calculations. If any chamber resists all proof stages, its ledger records the representative plane, exact centroid and thirteen signed clearance minima so a one-stable sample can be checked directly.
