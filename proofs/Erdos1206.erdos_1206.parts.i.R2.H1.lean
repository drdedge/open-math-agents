import OMAReductions.R_Erdos1206_erdos_1206_parts_i_R2
import Mathlib

/-! Proof of Erdos1206.erdos_1206.parts.i.R2.H1.
Taking `c = (k : ℝ)⁻¹ > 0`, `N ≤ k * S.card` gives `c * N ≤ S.card`. -/

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_i_R2.H1 := by
  rintro ⟨k, hk, hN⟩
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  refine ⟨(k : ℝ)⁻¹, inv_pos.mpr hkR, hN.mono fun N ⟨S, hsub, hsid, hle⟩ => ⟨S, hsub, hsid, ?_⟩⟩
  have hleR : (N : ℝ) ≤ (k : ℝ) * (S.card : ℝ) := by exact_mod_cast hle
  calc (k : ℝ)⁻¹ * (N : ℝ)
      ≤ (k : ℝ)⁻¹ * ((k : ℝ) * (S.card : ℝ)) := mul_le_mul_of_nonneg_left hleR (inv_nonneg.mpr hkR.le)
    _ = (S.card : ℝ) := by field_simp [hkR.ne']
