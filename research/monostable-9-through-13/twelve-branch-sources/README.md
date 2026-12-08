# Ordinary capped-source exclusions on twelve-face branch families

Each certificate proves infeasibility for the whole rooted shortest-blocker tree identified by its canonical index in sources.json. The search varied branches on the main path and the attachment points of terminal leaves. It used the root source together with one or two labels on the main path. All sources share a Gram matrix.

For each source, the lift uses eleven weighted blocks and eleven complementary blocks to impose the coefficient cap of 10/27. The respective two-source and three-source certificates have 45 and 67 positive-definite blocks. The contradiction holds at every Gram rank. The bound and model appear in the [facet cap derivation](../twelve-centroid/facet-cap.md) and the [multiple-source method](../twelve-multiple-sources/README.md).

Run `python -IBS replay.py` in this directory. The replay enumerates all 4,766 rooted trees, matches every stored parent array and source list, and verifies the integer dual for each tree. The final line of REPLAY.txt lists the distinct indices.
