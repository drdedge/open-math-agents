# Deepest-leaf root supports in ten-face trees 349 and 395

In either canonical shortest-blocker tree, every facet that minimizes the scalar product of its polar normal with the root normal is a deepest leaf. The possibilities are labels 7, 8 and 9 in tree 349 and labels 8 and 9 in tree 395. Within either tree these labels are equivalent by sibling symmetry. Ties among deepest leaves are allowed.

The existing four-step angle bound requires a minimizing facet at depth at least four. Indeed the capped opposite-root representation requires its root scalar product to be at most minus one third of the squared root norm. The replay enumerates all labels of depth at least four and verifies the exact dual that rules out the single depth-four label in each tree. The dual uses the shared facet mass and first and second facet-slack moments in the existing ten-face model, with sources 0 and 3 for tree 349 and 0 and 4 for tree 395. It imposes only weak root projection comparisons, so the exclusion also applies to tied minima.

Run `python -IBS replay.py` from this directory. The checker loads sibling research packages and uses exact integer and rational arithmetic. The deepest-leaf branches remain open.
