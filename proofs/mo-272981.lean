import OMAStatements.S_mo_272981

theorem OMA.solution : type_of% @OMA.S_mo_272981.main := by
  intro n r a
  rw [Matrix.diagonal_mul_diagonal, Matrix.exp_diagonal]
  congr 1
  ext i
  have hsumm : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (fun j => r j * a j) ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℝ) (fun j => r j * a j)
  have hproj := ContinuousLinearMap.map_tsum (ContinuousLinearMap.proj (R := ℝ) i) hsumm
  have hlhs : NormedSpace.exp (fun j => r j * a j) i = Real.exp (r i * a i) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    change ContinuousLinearMap.proj (R := ℝ) i (∑' k : ℕ, (k.factorial : ℝ)⁻¹ • (fun j => r j * a j) ^ k) = _
    rw [hproj]
    rfl
  rw [hlhs]
  change Real.exp (r i * a i) = Real.exp (a i) ^ (r i)
  rw [← Real.exp_mul, mul_comm]
