# Mixed facet moments on canonical tree 142

The prior exact Gram and physical edge constraints in ten-142 leave 61 complete root projection orders. Run `python -IB replay.py` to reconstruct those orders, verify the integer duals against the mixed models in ten-mixed-orders, and count the surviving completions.

The certificates use the two normal slacks indexed by 0 and 4, their boundary product moments, and the product wall caps derived in ten-mixed-orders. The search used principal submatrices of the joint PSD blocks. The replay verifies each dual against the full model.

The excluded prefixes are 87963, 89731, 89761, 98731, 98736, 987631254. They remove 26 complete orders. In ascending four-prefix order (8796, 8973, 8976, 9873, 9876), the remaining counts are 0, 12, 12, 0, 11. Tree 142 has 35 unresolved complete orders.

The first-order replay forces fifth label 3 after 8796. The certificate for 87963 therefore excludes the entire four-label prefix 8796. Prefix 9873 admits only fifth label 1 or 6, and the certificates for 98731 and 98736 exclude both.

Every surviving complete order has lower five labels {3,6,7,8,9}. The order inequalities are weak, so any tie across the fifth position would admit an alternative ordering with a different lower-five set. Thus the conditional separation from labels {0,1,2,4,5} is strict.
