import OMAReductions.R_Erdos367_erdos_367_parts_i_R3

theorem OMA.solution : OMA.R_Erdos367_erdos_367_parts_i_R3.H1 := by
  intro h k hk
  let P (n : ℕ) : ℕ := ∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m
  let e (n : ℕ) : ℝ := max 0 (Real.log (P n : ℝ) / Real.log (n : ℝ) - 2)
  refine ⟨e, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / c)
    obtain ⟨N, hN⟩ := h k hk j
    rw [Filter.eventually_atTop]
    refine ⟨max N 2, fun n hn => ?_⟩
    have hnN : N ≤ n := le_trans (le_max_left N 2) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
    obtain ⟨hP1, hPpow⟩ := hN n hnN
    have hPpos : (0 : ℝ) < (P n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hP1)
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hpowR : (P n : ℝ) ^ (j + 1) ≤ (n : ℝ) ^ (2 * (j + 1) + 1) := by
      exact_mod_cast hPpow
    have hlog_le : ((j + 1 : ℕ) : ℝ) * Real.log (P n : ℝ) ≤
        ((2 * (j + 1) + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by
      have hl := Real.log_le_log (by positivity) hpowR
      rwa [Real.log_pow, Real.log_pow] at hl
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hdiv_le : Real.log (P n : ℝ) / Real.log (n : ℝ) - 2 ≤ 1 / ((j : ℝ) + 1) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hlogn]
      have hcast : ((j : ℝ) + 1) * Real.log (P n : ℝ) ≤
          (2 * ((j : ℝ) + 1) + 1) * Real.log (n : ℝ) := by
        push_cast at hlog_le
        linarith
      have hmul : (1 / ((j : ℝ) + 1) + 2) * ((j : ℝ) + 1) = 2 * ((j : ℝ) + 1) + 1 := by
        field_simp; ring
      nlinarith
    have he_nonneg : 0 ≤ e n := le_max_left _ _
    have he_le : e n ≤ 1 / ((j : ℝ) + 1) := max_le (by positivity) hdiv_le
    have h1c : 1 / ((j : ℝ) + 1) ≤ c := by
      rw [div_le_iff₀ hj1_pos]
      have : 1 < (j : ℝ) * c := (div_lt_iff₀ hc).mp hj
      nlinarith
    rw [Real.norm_of_nonneg he_nonneg, Pi.one_apply, norm_one, mul_one]
    exact le_trans he_le h1c
  · obtain ⟨N, hN⟩ := h k hk 0
    rw [Filter.eventually_atTop]
    refine ⟨max N 2, fun n hn => ?_⟩
    have hnN : N ≤ n := le_trans (le_max_left N 2) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
    obtain ⟨hP1, _⟩ := hN n hnN
    have hPpos : (0 : ℝ) < (P n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hP1)
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hle_exp : Real.log (P n : ℝ) / Real.log (n : ℝ) ≤ 2 + e n := by
      have hmax : Real.log (P n : ℝ) / Real.log (n : ℝ) - 2 ≤ e n := le_max_right _ _
      linarith
    have hrpow : (P n : ℝ) = (n : ℝ) ^ (Real.log (P n : ℝ) / Real.log (n : ℝ)) := by
      rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < (n : ℝ)),
        mul_div_cancel₀ _ hlogn.ne', Real.exp_log hPpos]
    change (P n : ℝ) ≤ (n : ℝ) ^ (2 + e n)
    rw [hrpow]
    exact Real.rpow_le_rpow_of_exponent_le hn1.le hle_exp
