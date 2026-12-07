# Weak padding transfers eleven-label certificates to ten and nine labels

Run `python -B replay.py` from this folder. The script loads the adjacent eleven-face checker and replays its exact integer matrices. At this snapshot it excludes 1,203 of 1,842 eleven-label shapes. The transfer excludes 560 of 719 ten-label shapes and 254 of 286 nine-label shapes. The two JSON files give each smaller shape and a certified one-step enlargement. A parenthesized word encodes a root followed by its lexicographically sorted child words inside the matching pair of parentheses. The nine-face certificates in `../../nine-grams/nine.json.gz` already cover all 254 shapes and one more. Uncovered shapes make no assertion about realizability.

| Maximum depth | Ten excluded | Nine excluded |
| --- | ---: | ---: |
| 1 | 1 | 1 |
| 2 | 29 | 21 |
| 3 | 147 | 76 |
| 4 | 221 | 92 |
| 5 | 122 | 48 |
| 6 | 40 | 16 |
| 7 or greater | 0 | 0 |

## Why padding works

The eleven-label checks need a nonzero root, the polar support inclusion, weak edge inequalities, and the following weak comparisons where t is a nonroot label and p is its chosen parent. For q at depth less than depth(t)−1 one needs t·q ≤ t·t. For q at depth depth(t)−1 one needs t·q ≤ t·p. They do not require distinct normal vectors or strict inequalities in the padded system.

For any nonroot label v, make a second copy of v as a sibling with the same parent. Partition v's children in any way between the two copies. All original parent vectors and depths are preserved. Map both copies to v and all other labels to their originals. Every required comparison pulls back to the same comparison on the original tree, or to an equality if a competing parent maps to the chosen parent. Both copies of v inherit its original blocker. The repeated vector leaves the polar hull, directional minima, and support inclusion unchanged.

One may instead add a copy of the root as a leaf at depth one. Its blocker comparison is equality and its parent is the sole depth-zero label. For an old label at depth two, the new leaf becomes a potential competing parent. In the old tree the root was two layers nearer, so its dot product is at most the child's squared norm, in turn at most its chosen parent's dot product. For an old label at depth three or more the root already met the shallower-layer bound. At depth one the new leaf cannot be a competing parent. These arguments use weak inequalities and apply at both padding steps.

The replay enumerates every sibling split and root-leaf insertion up to unlabeled rooted isomorphism. At each transfer it also evaluates the same verified path-union queries on trees of the smaller size. Those decisions can be taken directly since the constraints refer only to the chosen paths and a minimizing support label ranges over the actual tree. Both methods certify exactly the same smaller sets in this run. The counts are bounds on the coverage of these tests, rather than assertions that the remaining shapes are feasible.

The same weak padding applies to a capped first-moment certificate. Write each negative polar normal divided by three as a convex combination of the normals, with zero on its own index and every coefficient at most 10/27. Duplicate one normal, assign the new index zero in every old column, and give a duplicate source the same column as its original source. The new column has zero at itself, just as required. All flattened Gram blocks are still actual scalar multiples of the duplicated Gram matrix. Ancestor projection rows are unchanged on each old path and a cloned root satisfies its one-step inequality. This argument is used for these weak Gram and barycentric exclusions in `face_tree_sweep.py`. The nine-face classification uses a separate geometric vertex truncation argument.
