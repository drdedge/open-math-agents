import OMAReductions.R_mo_212361_R1

theorem OMA.solution : OMA.R_mo_212361_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N, hN⟩ := h k
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hbound : ((k : ℝ) + 1) * |24 * (OMA.S_mo_212361.fewestCrossings n : ℝ) - (n : ℝ) ^ 4| <
      24 * (n : ℝ) ^ 4 := by
    have hi := hN n hnN
    have hcast : (((k : ℤ) + 1) * |24 * ((OMA.S_mo_212361.fewestCrossings n : ℕ) : ℤ) -
        1 * (n : ℤ) ^ 4| : ℤ) < (24 * (n : ℤ) ^ 4 : ℤ) := hi
    have hr : (((((k : ℤ) + 1) * |24 * ((OMA.S_mo_212361.fewestCrossings n : ℕ) : ℤ) -
        1 * (n : ℤ) ^ 4| : ℤ)) : ℝ) < ((24 * (n : ℤ) ^ 4 : ℤ) : ℝ) := by
      exact_mod_cast hcast
    push_cast at hr
    simpa [one_mul] using hr
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hden_pos : (0 : ℝ) < 24 * (n : ℝ) ^ 4 := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.dist_eq]
  have hdiff : (OMA.S_mo_212361.fewestCrossings n : ℝ) / (n : ℝ) ^ 4 - 1 / 24 =
      (24 * (OMA.S_mo_212361.fewestCrossings n : ℝ) - (n : ℝ) ^ 4) / (24 * (n : ℝ) ^ 4) := by
    field_simp
  rw [hdiff, abs_div, abs_of_pos hden_pos]
  have hlt1 : |24 * (OMA.S_mo_212361.fewestCrossings n : ℝ) - (n : ℝ) ^ 4| / (24 * (n : ℝ) ^ 4) <
      1 / ((k : ℝ) + 1) := by
    rw [div_lt_div_iff₀ hden_pos hk1_pos]
    linarith
  have hlt2 : 1 / ((k : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hk1_pos]
    have h1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
    nlinarith
  exact lt_trans hlt1 hlt2
