import OMAStatements.S_mo_114493

open OMA.S_mo_114493

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_114493.main) := by
  intro h
  let f : Fin 1 → (Fin 2 → ℂ) → ℂ := fun _ z => z 0 - 1
  have hf_bdd : ∀ i : Fin 1, BddHol (f i) := by
    intro i
    refine ⟨?_, 2, ?_⟩
    · exact ((differentiable_apply (0 : Fin 2)).sub (differentiable_const 1)).differentiableOn
    · intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hz0 : ‖z 0‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm z 0) hz
      have htri : ‖z 0 - 1‖ ≤ ‖z 0‖ + ‖(1 : ℂ)‖ := norm_sub_le (z 0) 1
      simp only [norm_one] at htri
      linarith
  have hf_nz : ∀ z ∈ Metric.ball (0 : Fin 2 → ℂ) 1, ∃ i : Fin 1, f i z ≠ 0 := by
    intro z hz
    refine ⟨0, ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hz0 : ‖z 0‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm z 0) hz
    intro heq
    have h1 : z 0 = 1 := sub_eq_zero.mp heq
    rw [h1, norm_one] at hz0
    linarith
  obtain ⟨g, hg_bdd, hsum⟩ := h 2 le_rfl 1 f hf_bdd hf_nz
  obtain ⟨_, M, hM⟩ := hg_bdd 0
  let ε : ℝ := 1 / (max M 0 + 2)
  have hε_pos : 0 < ε := by positivity
  have hε_lt1 : ε < 1 := by
    dsimp only [ε]
    rw [div_lt_one (by positivity)]
    linarith [le_max_right M 0]
  let z : Fin 2 → ℂ := fun _ => ((1 - ε : ℝ) : ℂ)
  have hz_mem : z ∈ Metric.ball (0 : Fin 2 → ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
    intro j
    change ‖((1 - ε : ℝ) : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have h1 := hsum z hz_mem
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, f] at h1
  have hdiff : z 0 - 1 = ((-ε : ℝ) : ℂ) := by
    change ((1 - ε : ℝ) : ℂ) - 1 = ((-ε : ℝ) : ℂ)
    push_cast
    ring
  rw [hdiff] at h1
  have hnorm := congrArg norm h1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hε_pos, norm_one] at hnorm
  have hgM : ‖g 0 z‖ ≤ M := hM z hz_mem
  have hle : ε * ‖g 0 z‖ ≤ ε * max M 0 :=
    mul_le_mul_of_nonneg_left (le_trans hgM (le_max_left M 0)) hε_pos.le
  have hlt : ε * max M 0 < 1 := by
    dsimp only [ε]
    rw [one_div_mul_eq_div, div_lt_one (by positivity)]
    linarith
  linarith
