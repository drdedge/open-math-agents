import OMAStatements.S_mo_421926

theorem OMA.solution : type_of% @OMA.S_mo_421926.main := by
  refine ⟨by decide, fun x y h => ?_⟩
  have hx : x ^ 2 ≤ 5 := by nlinarith [sq_nonneg y]
  have hy : y ^ 2 ≤ 5 := by nlinarith [sq_nonneg x]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
