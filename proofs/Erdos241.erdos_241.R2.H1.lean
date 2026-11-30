import OMAReductions.R_Erdos241_erdos_241_R2

theorem OMA.solution : OMA.R_Erdos241_erdos_241_R2.H1 := by
  intro h
  rw [Asymptotics.isEquivalent_iff_exists_eq_mul]
  refine ⟨fun N => if N = 0 then 1 else (Erdos241.f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3), ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    obtain ⟨M, hM⟩ := h k
    refine ⟨max M 1, fun N hN => ?_⟩
    have hNM : M ≤ N := le_trans (le_max_left M 1) hN
    have hN1 : 1 ≤ N := le_trans (le_max_right M 1) hN
    have hN0 : N ≠ 0 := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hrpos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hNpos _
    have hcube : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      norm_num
    obtain ⟨hlo, hhi⟩ := hM N hNM
    have hloR : ((k : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 ≤
        (((k : ℝ) + 1) * (Erdos241.f N 3 : ℝ)) ^ 3 := by
      rw [mul_pow, mul_pow, hcube]
      have hc : ((k ^ 3 * N : ℕ) : ℝ) ≤ (((k + 1) ^ 3 * Erdos241.f N 3 ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast hlo
      push_cast at hc
      linarith
    have hhiR : (((k : ℝ) + 1) * (Erdos241.f N 3 : ℝ)) ^ 3 ≤
        (((k : ℝ) + 2) * (N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
      rw [mul_pow, mul_pow, hcube]
      have hc : (((k + 1) ^ 3 * Erdos241.f N 3 ^ 3 : ℕ) : ℝ) ≤ (((k + 2) ^ 3 * N : ℕ) : ℝ) := by
        exact_mod_cast hhi
      push_cast at hc
      linarith
    have hpow_le : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ 3 ≤ b ^ 3 → a ≤ b := by
      intro a b ha hb hab
      by_contra hlt
      push Not at hlt
      have : b ^ 3 < a ^ 3 := pow_lt_pow_left₀ hlt hb (by norm_num)
      linarith
    have h1 : (k : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ ((k : ℝ) + 1) * (Erdos241.f N 3 : ℝ) :=
      hpow_le (by positivity) (by positivity) hloR
    have h2 : ((k : ℝ) + 1) * (Erdos241.f N 3 : ℝ) ≤ ((k : ℝ) + 2) * (N : ℝ) ^ ((1 : ℝ) / 3) :=
      hpow_le (by positivity) (by positivity) hhiR
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [if_neg hN0, Real.dist_eq, abs_lt]
    have hinv : 1 / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hk1_pos]
      have : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
      nlinarith
    have hlo_div : 1 - 1 / ((k : ℝ) + 1) ≤ (Erdos241.f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [le_div_iff₀ hrpos]
      have hmul : (1 - 1 / ((k : ℝ) + 1)) * ((k : ℝ) + 1) = (k : ℝ) := by field_simp; ring
      nlinarith
    have hhi_div : (Erdos241.f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) ≤ 1 + 1 / ((k : ℝ) + 1) := by
      rw [div_le_iff₀ hrpos]
      have hmul : (1 + 1 / ((k : ℝ) + 1)) * ((k : ℝ) + 1) = (k : ℝ) + 2 := by field_simp; ring
      nlinarith
    constructor <;> linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : N ≠ 0 := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hrpos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hNpos _
    simp only [Pi.mul_apply, if_neg hN0]
    rw [div_mul_cancel₀ _ hrpos.ne']
