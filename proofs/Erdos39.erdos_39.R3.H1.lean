import OMAReductions.R_Erdos39_erdos_39_R3

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos39_erdos_39_R3.H1 := by
  rintro ⟨A, hAinf, hAsid, hcore⟩
  refine ⟨A, hAinf, hAsid, fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  let k : ℕ := m + 3
  have hk2 : 2 < k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hinv_le : 1 / (k : ℝ) ≤ ε := by
    have h1 : 1 / (k : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : m + 1 ≤ k := by omega
      exact_mod_cast this
    exact le_trans h1 (le_of_lt (by simpa [Nat.cast_add, Nat.cast_one] using hm))
  obtain ⟨C, N₀, hN₀⟩ := hcore k hk2
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ), Filter.eventually_atTop.2 ⟨max N₀ 1, fun N hN => ?_⟩⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hexp_le : (1 / 2 - ε : ℝ) ≤ ((k - 2 : ℕ) : ℝ) / (2 * (k : ℝ)) := by
    have hksub : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub (by omega)
    rw [hksub]
    have hEq : ((k : ℝ) - 2) / (2 * (k : ℝ)) = 1 / 2 - 1 / (k : ℝ) := by field_simp
    linarith
  have hrpow_mono : (N : ℝ) ^ (1 / 2 - ε : ℝ) ≤ (N : ℝ) ^ (((k - 2 : ℕ) : ℝ) / (2 * (k : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le hN1R hexp_le
  have hpow_eq : ((N : ℝ) ^ (((k - 2 : ℕ) : ℝ) / (2 * (k : ℝ)))) ^ (2 * k) = (N : ℝ) ^ (k - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hNpos)]
    have hmul : (((k - 2 : ℕ) : ℝ) / (2 * (k : ℝ))) * ((2 * k : ℕ) : ℝ) = ((k - 2 : ℕ) : ℝ) := by
      push_cast; field_simp
    rw [hmul, Real.rpow_natCast]
  have hineqR : (N : ℝ) ^ (k - 2) ≤ ((C : ℝ) * (((Set.Icc 1 N) ∩ A).ncard : ℝ)) ^ (2 * k) := by
    have h1 : (N : ℝ) ^ (k - 2) ≤ (C : ℝ) ^ (2 * k) * (((Set.Icc 1 N) ∩ A).ncard : ℝ) ^ (2 * k) := by
      exact_mod_cast hN₀ N hN0
    simpa [mul_pow] using h1
  have hle_root : (N : ℝ) ^ (((k - 2 : ℕ) : ℝ) / (2 * (k : ℝ))) ≤ (C : ℝ) * (((Set.Icc 1 N) ∩ A).ncard : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by omega : 2 * k ≠ 0) (by positivity)
    rw [hpow_eq]
    exact hineqR
  have hle : (N : ℝ) ^ (1 / 2 - ε : ℝ) ≤ (C : ℝ) * (((Set.Icc 1 N) ∩ A).ncard : ℝ) :=
    le_trans hrpow_mono hle_root
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hNpos) _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hle
