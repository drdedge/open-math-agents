# Eleven-face exclusions using three capped source columns

Run `python -IBS replay.py` in this directory. The verifier enumerates all 1,842 rooted trees of size eleven, matches each archived parent array to its canonical index, and uses the standard eleven-face capped Gram checker from the sibling eleven-source-witnesses directory.

For each archived tree the source set consists of the root and two early vertices on a deepest path. The three opposite targets share one Gram matrix. Each certificate gives 61 strictly positive-definite integer dual blocks using only the original tree Gram rows, barycenter identities and the coefficient cap 10/27. Each of these shapes has already been shown feasible for every source pair in the sibling eleven-pair-classification archive, so three is the least possible number of columns for these exclusions. The 1232 three-source proof is stored separately in eleven-angular-sources.

The proof files use the standard capped-source format and are suitable as seeds for weak padding and zero-leaf deletion. REPLAY.txt lists the verified labels and complete parent arrays.
