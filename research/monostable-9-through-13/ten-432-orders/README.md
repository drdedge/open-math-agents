# Four bottom-four exclusions on tree 432

The tree consists of the two paths 0–1–2–3–4 and 0–5–6–7–8–9. List the facets by increasing scalar product with the root normal a₀. The earlier ranked Gram certificates leave 17 possibilities for the first four labels. Exact certificates with shared physical facet masses exclude 9832, 9834, 9837 and 9842. In particular, the three smallest projections cannot occur in order 9,8,3. Thirteen bottom-four alternatives remain.

Each branch supplies weak projection inequalities, so it includes ties. The two source slacks are those of facets 0 and 9. The model uses the common facet cone masses and their source-weighted Gram matrices, the two ends of the root ray, and the divergence inequalities summed over every lower set in the stated prefix. A positive definite dual multiplier on each used matrix cone and the scalar residual give an exact contradiction. [Physical moment model](../ten-physical-roots/README.md) · [Derivation of the lower-set inequalities](../ten-physical-roots/derivations/edge-identity.md)

Run `python -IB replay.py` here with standard Python 3. The replay independently checks the earlier prefix duals, enumerates all 5,040 bottom-four choices, reconstructs the physical model on each new branch and verifies its integer dual. [Output](REPLAY.txt)
