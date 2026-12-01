import OMAReductions.R_Green76_green_76_variants_weak_net_R1

open scoped Finset

theorem OMA.solution : OMA.R_Green76_green_76_variants_weak_net_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨(C : ℝ), fun k hk A => ?_⟩
  obtain ⟨A', hle, hhit⟩ := hC k hk A
  refine ⟨A', ?_, hhit⟩
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hleR : (k : ℝ) * (#A' : ℝ) ≤ (C : ℝ) * (#A : ℝ) := by exact_mod_cast hle
  rw [le_div_iff₀ hkR]
  linarith
