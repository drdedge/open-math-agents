import OMAReductions.R_CramerConjecture_cramer_conjecture_R2

theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_R2.H1 := by
  rintro ⟨C, N, hCN⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * (C : ℝ), Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  have hgap : (primeGap n : ℝ) ≤ (C : ℝ) * ((Nat.log 2 (Nat.nth Nat.Prime n) : ℝ)) ^ 2 := by
    exact_mod_cast hCN n hn
  have hp : (Nat.nth Nat.Prime n).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hp_pos : 0 < Nat.nth Nat.Prime n := hp.pos
  have hpow : (2 : ℝ) ^ (Nat.log 2 (Nat.nth Nat.Prime n)) ≤ (Nat.nth Nat.Prime n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hp_pos.ne'
  have hlog_le : (Nat.log 2 (Nat.nth Nat.Prime n) : ℝ) * Real.log 2 ≤
      Real.log (Nat.nth Nat.Prime n : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at h1
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hnatlog_le : (Nat.log 2 (Nat.nth Nat.Prime n) : ℝ) ≤
      2 * Real.log (Nat.nth Nat.Prime n : ℝ) := by
    nlinarith
  have hsq : ((Nat.log 2 (Nat.nth Nat.Prime n) : ℝ)) ^ 2 ≤
      4 * (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2 := by
    have hnn : 0 ≤ (Nat.log 2 (Nat.nth Nat.Prime n) : ℝ) := Nat.cast_nonneg _
    nlinarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hCnn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg _
  nlinarith
