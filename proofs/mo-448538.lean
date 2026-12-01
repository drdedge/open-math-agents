import OMAStatements.S_mo_448538

open OMA.S_mo_448538

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448538.main) := by
  rintro ⟨B, hB⟩
  let N := B 2
  let ε : ℝ := (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ N
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
  have hpow_le : (1 / 2 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 4 := by dsimp [ε]; nlinarith
  let c : ℝ := 1 - 2 * ε
  have hc_pos : 0 < c := by dsimp [c]; linarith
  let p : Polynomial ℝ :=
    Polynomial.C (4 * c) * Polynomial.X ^ 2 + Polynomial.C (-4 * c) * Polynomial.X + Polynomial.C (c + ε)
  have hp_eval : ∀ x : ℝ, p.eval x = c * (2 * x - 1) ^ 2 + ε := by
    intro x
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hp_deg : p.natDegree = 2 := by
    have hlead : p.coeff 2 = 4 * c := by
      simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    have hdeg_le : p.natDegree ≤ 2 := by
      dsimp only [p]
      compute_degree!
    have hdeg_ge : 2 ≤ p.natDegree := by
      apply Polynomial.le_natDegree_of_ne_zero
      rw [hlead]
      linarith
    omega
  have hp_Icc : ∀ x ∈ Set.Icc (0 : ℝ) 1, p.eval x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    rw [hp_eval]
    have hsq0 : 0 ≤ (2 * x - 1) ^ 2 := sq_nonneg _
    have hsq1 : (2 * x - 1) ^ 2 ≤ 1 := by
      have : -1 ≤ 2 * x - 1 ∧ 2 * x - 1 ≤ 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      nlinarith
    exact ⟨by nlinarith, by dsimp [c]; nlinarith⟩
  have hp_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, p.eval x ∈ Set.Ioo (0 : ℝ) 1 := by
    intro x hx
    rw [hp_eval]
    have hsq0 : 0 ≤ (2 * x - 1) ^ 2 := sq_nonneg _
    have hsq1 : (2 * x - 1) ^ 2 < 1 := by
      have : -1 < 2 * x - 1 ∧ 2 * x - 1 < 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      nlinarith
    exact ⟨by nlinarith, by dsimp [c]; nlinarith⟩
  obtain ⟨n, hn_le, b, hb_mem, hp_eq⟩ := hB p hp_Icc hp_Ioo
  rw [hp_deg] at hn_le
  let i0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  have hp0 : p.eval 0 = b i0 := by
    rw [hp_eq, Polynomial.eval_finset_sum]
    rw [Finset.sum_eq_single i0]
    · simp [i0]
    · intro k _ hk
      have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
      simp [zero_pow hk0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hp_half_ge : b i0 * (1 / 2 : ℝ) ^ n ≤ p.eval (1 / 2) := by
    rw [hp_eq, Polynomial.eval_finset_sum]
    let g : Fin (n + 1) → ℝ := fun k =>
      (Polynomial.C (b k * (n.choose k.val : ℝ)) *
        Polynomial.X ^ k.val * (1 - Polynomial.X) ^ (n - k.val)).eval (1 / 2 : ℝ)
    have hterm : g i0 = b i0 * (1 / 2 : ℝ) ^ n := by
      simp only [g, i0, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one, Nat.choose_zero_right,
        Nat.cast_one, mul_one, pow_zero, Nat.sub_zero]
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [h12]
    rw [← hterm]
    exact Finset.single_le_sum (f := g) (fun k _ => by
      simp only [g, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
      have hbk : 0 ≤ b k := (hb_mem k).1
      have hhalf : (0 : ℝ) ≤ 1 - 1 / 2 := by norm_num
      positivity) (Finset.mem_univ i0)
  have hval0 : p.eval 0 = 1 - ε := by
    rw [hp_eval]; dsimp [c]; ring
  have hval_half : p.eval (1 / 2) = ε := by
    rw [hp_eval]; ring
  have hpow_mono : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn_le
  have hb0_eq : b i0 = 1 - ε := by linarith
  rw [hb0_eq, hval_half] at hp_half_ge
  have h1 : (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ N ≤ (1 - ε) * (1 / 2 : ℝ) ^ n := by
    calc (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ N
        ≤ (1 - ε) * (1 / 2 : ℝ) ^ N := by nlinarith
      _ ≤ (1 - ε) * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hpow_mono (by linarith)
  dsimp only [ε] at h1 hp_half_ge
  linarith
