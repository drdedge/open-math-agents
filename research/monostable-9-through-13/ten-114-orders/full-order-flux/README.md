# Physical exclusions for the full root orders of ten-face tree 114

Ten integer certificates eliminate 60 previously open canonical full orders, reducing 210 to 150. The entire four-label prefixes 8765 and 8967 are excluded, leaving nine bottom-four branches. No ten-face tree is eliminated by these exclusions.

The [previous supplement](../README.md) left 210 inequivalent complete orders of the root projections for parent array (0,0,0,3,4,5,6,7,8). The digits in a prefix are consecutive facet labels in increasing order of a₀·aᵢ. Ordering terminal siblings 1 and 2 fixes their interchange symmetry. Ties are allowed by all comparisons.

For each certified prefix, the same physical pyramid volumes Hₖ and facet first moments μₕₖ satisfy the center-of-volume balance identities, the planar centroid bounds at supported points and the [ranked edge-flux constraints](../../ten-physical-roots/README.md). Some four-label prefixes already contradict the coupled balances. For others, adding a fifth or sixth ranked projection supplies the required comparisons. The source labels in each certificate specify which facet slacks enter the coupled balance equations. A certificate applies to every full order extending its prefix.

From this directory run `python -IB replay.py`. The checker uses Python’s standard library and the frozen model in the neighboring research packages. Alternatively pass the research directory explicitly. The [manifest](manifest.json) records the source labels for each certificate and lists every remaining order. Each archive is an integer conic dual checked by fraction-free positive-definiteness tests and exact residual bounds. Run `python -IB ../replay_joint.py` to replay the previous 210-order classification independently.
