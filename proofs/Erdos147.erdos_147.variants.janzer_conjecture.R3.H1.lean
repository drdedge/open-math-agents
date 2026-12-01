import OMAReductions.R_Erdos147_erdos_147_variants_janzer_conjecture_R3

open Filter Asymptotics SimpleGraph

theorem OMA.solution : OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3.H1 := by
  intro h r hr ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  let k : ℕ := m + 1
  have hk : 0 < k := Nat.succ_pos m
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hinv : 1 / (k : ℝ) < ε := by simpa [k, Nat.cast_add, Nat.cast_one] using hm
  obtain ⟨q, H, hq, hreg, C, N, hN⟩ := h r hr k hk
  refine ⟨q, H, hq, hreg, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ), Filter.eventually_atTop.2 ⟨max N 1, fun n hn => ?_⟩⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hpow_eq :
      ((n : ℝ) ^ (2 - 2 / (r : ℝ) + 1 / (k : ℝ))) ^ (r * k) * (n : ℝ) ^ (2 * k) =
        (n : ℝ) ^ (2 * r * k + r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnpos),
      ← Real.rpow_natCast (n : ℝ) (2 * k), ← Real.rpow_add hnpos,
      ← Real.rpow_natCast (n : ℝ) (2 * r * k + r)]
    congr 1
    push_cast
    field_simp
    ring
  have hineqR :
      (extremalNumber n H : ℝ) ^ (r * k) * (n : ℝ) ^ (2 * k) ≤
        ((C : ℝ) * (n : ℝ) ^ (2 - 2 / (r : ℝ) + 1 / (k : ℝ))) ^ (r * k) * (n : ℝ) ^ (2 * k) := by
    have h1 : (extremalNumber n H : ℝ) ^ (r * k) * (n : ℝ) ^ (2 * k) ≤
        (C : ℝ) ^ (r * k) * (n : ℝ) ^ (2 * r * k + r) := by exact_mod_cast hN n hnN
    rw [mul_pow, mul_assoc, hpow_eq]
    exact h1
  have hcancel :
      (extremalNumber n H : ℝ) ^ (r * k) ≤
        ((C : ℝ) * (n : ℝ) ^ (2 - 2 / (r : ℝ) + 1 / (k : ℝ))) ^ (r * k) :=
    le_of_mul_le_mul_right hineqR (by positivity)
  have hroot : (extremalNumber n H : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ (2 - 2 / (r : ℝ) + 1 / (k : ℝ)) :=
    le_of_pow_le_pow_left₀ (by positivity : r * k ≠ 0) (by positivity) hcancel
  have hmono :
      (n : ℝ) ^ (2 - 2 / (r : ℝ) + 1 / (k : ℝ)) ≤ (n : ℝ) ^ (2 - 2 / (r : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1R (by linarith)
  have hle : (extremalNumber n H : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ (2 - 2 / (r : ℝ) + ε) :=
    le_trans hroot (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg C))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hnpos) _)]
  exact hle
