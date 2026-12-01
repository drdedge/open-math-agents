import OMAReductions.R_Green36_green_36_variants_cks05_R1

open Filter
open scoped Pointwise

theorem OMA.solution : OMA.R_Green36_green_36_variants_cks05_R1.H1 := by
  intro h ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  let j : ℕ := m + 1
  have hj : 0 < j := Nat.succ_pos m
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hinv : 1 / (j : ℝ) < ε := by simpa [j, Nat.cast_add, Nat.cast_one] using hm
  have hfreq := (h j hj).and_eventually (Filter.eventually_ge_atTop 1)
  refine hfreq.mono fun n ⟨⟨H, hACG, hFin, A, B, hHlo, hHhi, hAB, hSDP⟩, hn1⟩ => ?_
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlo_pow : ((n : ℝ) ^ (2 - 1 / (j : ℝ))) ^ j * (n : ℝ) = (n : ℝ) ^ (2 * j) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnpos)]
    have hexp : (2 - 1 / (j : ℝ)) * (j : ℝ) = ((2 * j - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)]; push_cast; field_simp
    rw [hexp, Real.rpow_natCast, ← pow_succ, show 2 * j - 1 + 1 = 2 * j by omega]
  have hhi_pow : ((n : ℝ) ^ (2 + 1 / (j : ℝ))) ^ j = (n : ℝ) ^ (2 * j + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnpos), ← Real.rpow_natCast (n : ℝ) (2 * j + 1)]
    congr 1; push_cast; field_simp
  have hHlo_r : (n : ℝ) ^ (2 - ε) ≤ (Nat.card H : ℝ) := by
    have h1 : ((n : ℝ) ^ (2 - 1 / (j : ℝ))) ^ j * (n : ℝ) ≤ (Nat.card H : ℝ) ^ j * (n : ℝ) := by
      rw [hlo_pow]; exact_mod_cast hHlo
    have h2 := le_of_mul_le_mul_right h1 hnpos
    have h3 : (n : ℝ) ^ (2 - 1 / (j : ℝ)) ≤ (Nat.card H : ℝ) :=
      le_of_pow_le_pow_left₀ (by omega : j ≠ 0) (Nat.cast_nonneg _) h2
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hn1R (by linarith)) h3
  have hHhi_r : (Nat.card H : ℝ) ≤ (n : ℝ) ^ (2 + ε) := by
    have h1 : (Nat.card H : ℝ) ^ j ≤ ((n : ℝ) ^ (2 + 1 / (j : ℝ))) ^ j := by
      rw [hhi_pow]; exact_mod_cast hHhi
    have h2 : (Nat.card H : ℝ) ≤ (n : ℝ) ^ (2 + 1 / (j : ℝ)) :=
      le_of_pow_le_pow_left₀ (by omega : j ≠ 0) (Real.rpow_nonneg (le_of_lt hnpos) _) h1
    exact le_trans h2 (Real.rpow_le_rpow_of_exponent_le hn1R (by linarith))
  refine ⟨H, hACG, hFin, A, B, hHlo_r, hHhi_r, fun i => ?_, hSDP⟩
  have h1 : ((n : ℝ) ^ (2 - 1 / (j : ℝ))) ^ j * (n : ℝ) ≤ (((A i).card * (B i).card : ℕ) : ℝ) ^ j * (n : ℝ) := by
    rw [hlo_pow]; exact_mod_cast hAB i
  have h2 := le_of_mul_le_mul_right h1 hnpos
  have h3 : (n : ℝ) ^ (2 - 1 / (j : ℝ)) ≤ ((A i).card : ℝ) * ((B i).card : ℝ) := by
    have := le_of_pow_le_pow_left₀ (by omega : j ≠ 0) (Nat.cast_nonneg _) h2
    simpa [Nat.cast_mul] using this
  exact le_trans (Real.rpow_le_rpow_of_exponent_le hn1R (by linarith)) h3
