# The ordinary all-source Gram model on the remaining eleven-facet trees

The 16 integer witnesses in this directory fill the gap in the eleven-facet ordinary all-source census. Combined with the 269 previously verified explicit or padded witnesses, every one of the 285 physically unresolved eleven-facet tree shapes has a feasible point in this relaxation. Consequently an unconditional infeasibility certificate using just this lifted model cannot eliminate any of them. The physical problem still requires three-dimensional normals, the actual centroid, and genuine scalar products of source weights with a common Gram matrix. [Earlier witness census and transfer proof](../ordinary-source-padding/README.md)

Zero-leaf padding and sibling splitting propagate the expanded seed set to 1,216 of the 1,394 open twelve-facet shapes and 4,547 of the 5,796 open thirteen-facet shapes at this checkpoint. These are feasibility counts for the ordinary relaxation.

Run `python -IBS replay.py`. Its public `verify_all()` returns the canonical eleven-facet indices. The verifier needs only the standard library and the sibling Gram checker and tree enumerator. It reconstructs each parent array in canonical order before checking the compressed witness. [Exact replay](REPLAY.txt)

## What the integer data certify

Each record stores the parent array, one symmetric integer matrix X and ten symmetric integer blocks Bₕₖ for every source h, one for each k≠h. All matrices use the standard packed upper triangle. The replay verifies these equalities exactly:

    ∑ₖ Bₕₖ = X
    Xᵢₕ + 3∑ₖ (Bₕₖ)ᵢₖ = 0    for every i and h.

It checks positive definiteness of X, every Bₕₖ and every cap complement 10X−27Bₕₖ by fraction-free integer elimination. Each of the 221 matrices per record satisfies every homogeneous blocker-edge, predecessor and ancestor projection inequality. In particular X₀₀>0. The full-rank X serves as a witness for the lifted model; a physical Gram matrix of eleven spatial vectors would have rank at most three.

For discovery, each tree was solved with all eleven source columns at once. After a common rescaling, the entries of X were rounded to multiples of three. For each source, one block absorbed the exact normalization residual. Equal and opposite integer corrections in two blocks then enforced the stationarity equations without changing their sum. The replay checks the resulting data directly.
