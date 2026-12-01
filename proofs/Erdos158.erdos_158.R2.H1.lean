import OMAReductions.R_Erdos158_erdos_158_R2

open Filter Real

theorem OMA.solution : OMA.R_Erdos158_erdos_158_R2.H1 := by
  intro h A hAinf hB2
  let u : ℕ → ℝ := fun N => ((A ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ (-1 / 2 : ℝ)
  have hu_nn : ∀ N : ℕ, 0 ≤ u N := fun N => by
    dsimp only [u]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨0, Filter.eventually_map.2 (Filter.Eventually.of_forall hu_nn)⟩
  have hle_zero : liminf u atTop ≤ 0 := by
    by_contra hpos
    push_neg at hpos
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    let k : ℕ := m + 1
    have hkR : (0 : ℝ) < (k : ℝ) := by positivity
    have hfreq : ∃ᶠ N in atTop, u N ≤ 1 / (k : ℝ) := by
      rw [Filter.frequently_atTop]
      intro N₀
      obtain ⟨N, hNge, hlt⟩ := h A hAinf hB2 k N₀
      refine ⟨N, hNge, ?_⟩
      have hNpos_nat : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hlt
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos_nat
      have hltR : (k : ℝ) ^ 2 * ((A ∩ Set.Iio N).ncard : ℝ) ^ 2 < (N : ℝ) := by
        exact_mod_cast hlt
      have hsqrt_sq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt (le_of_lt hNpos)
      have hkc_lt : (k : ℝ) * ((A ∩ Set.Iio N).ncard : ℝ) < Real.sqrt (N : ℝ) := by
        by_contra hge
        push_neg at hge
        have : (Real.sqrt (N : ℝ)) ^ 2 ≤ ((k : ℝ) * ((A ∩ Set.Iio N).ncard : ℝ)) ^ 2 := by
          nlinarith [Real.sqrt_nonneg (N : ℝ)]
        nlinarith
      have hpow_eq : (N : ℝ) ^ (-1 / 2 : ℝ) = (Real.sqrt (N : ℝ))⁻¹ := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (le_of_lt hNpos), Real.sqrt_eq_rpow]
      dsimp only [u]
      rw [hpow_eq, ← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr hNpos)]
      have h1 : ((A ∩ Set.Iio N).ncard : ℝ) ≤ Real.sqrt (N : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ hkR]; linarith
      linarith [show (1 / (k : ℝ)) * Real.sqrt (N : ℝ) = Real.sqrt (N : ℝ) / (k : ℝ) by ring]
    have hlim_le : liminf u atTop ≤ 1 / (k : ℝ) := Filter.liminf_le_of_frequently_le hfreq hbdd_ge
    have hm' : 1 / (k : ℝ) < liminf u atTop := by simpa [k, Nat.cast_add, Nat.cast_one] using hm
    linarith
  have hge_zero : 0 ≤ liminf u atTop := by
    have hcobdd_ge : Filter.IsCoboundedUnder (· ≥ ·) atTop u := by
      refine ⟨1, fun a ha => ?_⟩
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Filter.eventually_map.1 ha)
      obtain ⟨M, hMge, hMlt⟩ := h A hAinf hB2 1 N
      have hMpos_nat : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hMlt
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos_nat
      have hMltR : ((A ∩ Set.Iio M).ncard : ℝ) ^ 2 < (M : ℝ) := by
        have : (1 : ℝ) ^ 2 * ((A ∩ Set.Iio M).ncard : ℝ) ^ 2 < (M : ℝ) := by exact_mod_cast hMlt
        linarith
      have hsqrt_sq : (Real.sqrt (M : ℝ)) ^ 2 = (M : ℝ) := Real.sq_sqrt (le_of_lt hMpos)
      have hc_lt : ((A ∩ Set.Iio M).ncard : ℝ) < Real.sqrt (M : ℝ) := by
        by_contra hge
        push Not at hge
        have : (Real.sqrt (M : ℝ)) ^ 2 ≤ ((A ∩ Set.Iio M).ncard : ℝ) ^ 2 := by
          nlinarith [Real.sqrt_nonneg (M : ℝ)]
        nlinarith
      have huM_le : u M ≤ 1 := by
        dsimp only [u]
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (le_of_lt hMpos),
          ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, div_le_one (Real.sqrt_pos.mpr hMpos)]
        exact le_of_lt hc_lt
      exact le_trans (hN M hMge) huM_le
    exact Filter.le_liminf_of_le hcobdd_ge (Filter.Eventually.of_forall hu_nn)
  exact le_antisymm hle_zero hge_zero
