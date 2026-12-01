import OMAReductions.R_Erdos325_erdos_325_R3

open Asymptotics Filter

theorem OMA.solution : OMA.R_Erdos325_erdos_325_R3.H1 := by
  intro h k hk
  obtain ⟨C, N₀, hC1, hN₀⟩ := h k hk
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ), Filter.eventually_atTop.2 ⟨max N₀ 1, fun x hx => ?_⟩⟩
  have hxN : N₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hpow_eq : ((x : ℝ) ^ (3 / (k : ℝ))) ^ k = (x : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hxpos)]
    have : (3 / (k : ℝ)) * (k : ℝ) = 3 := div_mul_cancel₀ 3 (ne_of_gt hkR)
    rw [this]
    norm_cast
  have hCpow : (C : ℝ) ≤ (C : ℝ) ^ k :=
    le_self_pow₀ (by exact_mod_cast hC1) (by omega)
  have hineqR : (x : ℝ) ^ 3 ≤ ((C : ℝ) * (Erdos325.cardIsSumThreePowerBelow k x : ℝ)) ^ k := by
    have h1 : (x : ℝ) ^ 3 ≤ (C : ℝ) * (Erdos325.cardIsSumThreePowerBelow k x : ℝ) ^ k := by
      exact_mod_cast hN₀ x hxN
    have h2 : (C : ℝ) * (Erdos325.cardIsSumThreePowerBelow k x : ℝ) ^ k ≤
        (C : ℝ) ^ k * (Erdos325.cardIsSumThreePowerBelow k x : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hCpow (by positivity)
    simpa [mul_pow] using le_trans h1 h2
  have hle : (x : ℝ) ^ (3 / (k : ℝ)) ≤ (C : ℝ) * (Erdos325.cardIsSumThreePowerBelow k x : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by positivity)
    rw [hpow_eq]
    exact hineqR
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hxpos) _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hle
