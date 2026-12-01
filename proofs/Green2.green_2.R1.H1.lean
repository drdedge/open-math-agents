import OMAReductions.R_Green2_green_2_R1

open Filter

theorem OMA.solution : OMA.R_Green2_green_2_R1.H1 := by
  intro h
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1 A hA
  have hbound := hn A hA
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hlt_pow : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hlog_lt : Real.log (n : ℝ) < ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := by
    calc Real.log (n : ℝ)
        < Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) := Real.log_lt_log hn_pos hlt_pow
      _ = ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
  have hlog2 : Real.log 2 < 7 / 10 := by
    have := Real.log_two_lt_d9
    linarith
  have h10log : 10 * Real.log (n : ℝ) ≤ 7 * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpow : (10 * Real.log (n : ℝ)) ^ 100 ≤ (7 * ((Nat.log 2 n + 1 : ℕ) : ℝ)) ^ 100 :=
    pow_le_pow_left₀ (by linarith) h10log 100
  have hbound_r : (7 * ((Nat.log 2 n + 1 : ℕ) : ℝ)) ^ 100 ≤
      (10 : ℝ) ^ 100 * (Green2.maxRestrictedSumAvoidingSubsetSize A : ℝ) := by
    exact_mod_cast hbound
  have hmul : (10 : ℝ) ^ 100 * (Real.log (n : ℝ)) ^ 100 ≤
      (10 : ℝ) ^ 100 * (Green2.maxRestrictedSumAvoidingSubsetSize A : ℝ) := by
    rw [← mul_pow]
    exact hpow.trans hbound_r
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ 100 := by positivity
  exact le_of_mul_le_mul_left hmul h10_pos
