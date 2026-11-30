import OMAReductions.R_Erdos544_erdos_544_parts_ii_R2

theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_ii_R2.H1 := by
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / c)
  have hMpos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    subst hM0
    have : (0 : ℝ) < 1 / c := by positivity
    linarith
  obtain ⟨N, hN⟩ := h M
  rw [Filter.eventually_atTop]
  refine ⟨N, fun k hk => ?_⟩
  have hi := hN k hk
  have hr : (M : ℝ) * |(SimpleGraph.classicalRamsey 3 (k + 1) : ℝ) -
      (SimpleGraph.classicalRamsey 3 k : ℝ)| ≤ (k : ℝ) := by
    have hc1 : (((M : ℤ) * |(SimpleGraph.classicalRamsey 3 (k + 1) : ℤ) -
        (SimpleGraph.classicalRamsey 3 k : ℤ)| : ℤ) : ℝ) ≤ ((k : ℤ) : ℝ) := by
      exact_mod_cast hi
    push_cast at hc1
    exact hc1
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have h1 : 1 < (M : ℝ) * c := (div_lt_iff₀ hc).mp hM
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg k)]
  have hnn : 0 ≤ |(SimpleGraph.classicalRamsey 3 (k + 1) : ℝ) -
      (SimpleGraph.classicalRamsey 3 k : ℝ)| := abs_nonneg _
  nlinarith
