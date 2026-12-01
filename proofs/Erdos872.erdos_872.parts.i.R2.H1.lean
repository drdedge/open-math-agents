import OMAReductions.R_Erdos872_erdos_872_parts_i_R2

theorem OMA.solution : OMA.R_Erdos872_erdos_872_parts_i_R2.H1 := by
  rintro ⟨k, hk, hev⟩
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨1 / (k : ℝ), by positivity, hev.mono fun n hn => ?_⟩
  have hnR : (n : ℝ) ≤ (k : ℝ) * (Erdos872.L n : ℝ) := by exact_mod_cast hn
  rw [ge_iff_le, one_div_mul_eq_div, div_le_iff₀ hkR]
  linarith
