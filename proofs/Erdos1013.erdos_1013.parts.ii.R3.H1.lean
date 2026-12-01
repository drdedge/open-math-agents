import OMAReductions.R_Erdos1013_erdos_1013_parts_ii_R3

theorem OMA.solution : OMA.R_Erdos1013_erdos_1013_parts_ii_R3.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun j hj => ?_⟩
  have hi := hN j hj
  have hposZ : (0 : ℤ) < (Erdos1013.h3 j : ℤ) := by
    have hnn : (0 : ℤ) ≤ ((k : ℤ) + 1) * |1 * ((Erdos1013.h3 (j + 1) : ℕ) : ℤ) - 1 * ((Erdos1013.h3 j : ℕ) : ℤ)| := by
      positivity
    linarith
  have hposR : (0 : ℝ) < (Erdos1013.h3 j : ℝ) := by exact_mod_cast hposZ
  have hr : ((k : ℝ) + 1) * |(Erdos1013.h3 (j + 1) : ℝ) - (Erdos1013.h3 j : ℝ)| < (Erdos1013.h3 j : ℝ) := by
    have hc : (((((k : ℤ) + 1) * |1 * ((Erdos1013.h3 (j + 1) : ℕ) : ℤ) - 1 * ((Erdos1013.h3 j : ℕ) : ℤ)| : ℤ)) : ℝ) <
        ((1 * ((Erdos1013.h3 j : ℕ) : ℤ) : ℤ) : ℝ) := by exact_mod_cast hi
    push_cast at hc
    simpa [one_mul] using hc
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.dist_eq]
  have hdiff : (Erdos1013.h3 (j + 1) : ℝ) / (Erdos1013.h3 j : ℝ) - 1 =
      ((Erdos1013.h3 (j + 1) : ℝ) - (Erdos1013.h3 j : ℝ)) / (Erdos1013.h3 j : ℝ) := by
    field_simp
  rw [hdiff, abs_div, abs_of_pos hposR]
  have hlt1 : |(Erdos1013.h3 (j + 1) : ℝ) - (Erdos1013.h3 j : ℝ)| / (Erdos1013.h3 j : ℝ) < 1 / ((k : ℝ) + 1) := by
    rw [div_lt_div_iff₀ hposR hk1_pos]
    linarith
  have hlt2 : 1 / ((k : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hk1_pos]
    have h1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
    nlinarith
  exact lt_trans hlt1 hlt2
