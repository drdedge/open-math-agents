# Six-vertex cutting planes on the 91 deletion controls

All 9,036 families have at least two strictly stable faces throughout the admissible family. The first successful certificate is a retained-hull proof for 3,448 masks, a shallow cone proof for 5,563, a deep cone proof for 15 and a nested cone proof for 10. All masks have eight crossing edges. The 5,588 successes beyond the retained-hull test include the 81 previously counted for deletion (9,10), adding 5,507 distinct exclusions. [Per-control audit](AUDIT.json) · [Classification receipt](CENSUS.txt)

Each control removes two planes from the fourteen-plane starting construction, then varies one cutting plane on the resulting twelve-facet solid. A family fixes which six of its twenty vertices the cut strictly removes and requires all thirteen final facets to survive. Vertex numbers are local to the deletion pair.

## Exact certificates

The arrangement census enumerates admissible masks using the unrestricted plane rays. The verifier independently constructs the rays compatible with removing six vertices and checks a strict witness for each mask by summing its compatible generators. It recomputes the retained-hull test on relevant realizable supersets. Passing a superset test also covers the smaller removed mask because the inner retained hull enlarges. Stage 1 records these hull successes. For each control, the independent frozen all-size census supplies both the expected number of admissible masks and its expected number of hull successes. [All-size census](../thirteen-four-vertex-cuts/ALL-SANDWICH.txt)

For the rest, the verifier triangulates the removed cap using the six removed vertices and the crossing-edge tips. On each simplex of cutting-plane rays, each tip fraction is bounded by its extreme defined values at the generating rays. Determinants are affine in each of the moving tips separately. Their corner bounds, applied to the cap volume and first moments, enclose the corresponding projected moments of the retained body. The polarized clearance inequalities use these enclosures to prove strict stability or eliminate possible blockers. Each actual blocker of a nonstable face is closer to the interior centroid, so two disjoint sets closed under possible blockers force two distinct strictly stable faces. The ray support tests allow contact with retained vertices whenever all thirteen facets survive. [Cone proof](../thirteen-five-polarized-pilot/README.md)

Stage 2 uses a 1/1024 fraction grid, depth 12 and a 1,600-simplex budget. Stage 3 uses a 1/65536 grid, depth 28 and a 20,000-simplex budget. Stage 4 retains the fine grid, allows cone depth 24 and 10,000 simplices, and from cone depth six can bisect a widest fraction interval up to six times. Both closed children must pass. [Nested proof](../thirteen-five-all-controls/README.md)

## Reproduction

Run `python -IBS replay.py` to regenerate every row using the Python standard library. Use `--workers N` to select the process count or `--pair I J` to replay one control. Run `python -IBS audit.py` for a fast comparison with the per-control all-size census. Each ledger file is named for its deleted planes. Rows are ordered by mask and contain the mask, crossing-edge count, first successful stage, visited simplices, and initial simplex count. Hull rows use zeroes for the last two fields. Stage counts are disjoint.

The original census reused the published cone proofs for deletion (9,10) after checking membership and hull successes. The portable verifier regenerates that pair directly. The isolated replays check this control and a control that uses both deep and nested subdivision. [Deletion (9,10)](REPLAY-KNOWN.txt) · [Deletion (0,3)](REPLAY-NESTED.txt)
