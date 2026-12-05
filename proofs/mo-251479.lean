import OMAStatements.S_mo_251479
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_251479.main := by
  intro n E _ _ T p U V C K hU hV hC hK hmaps hprob hT hTb hp hpb x δ hx hxd
  have hd : ∀ z ∈ U, DifferentiableAt ℝ (p ∘ T) z := fun z hz =>
    (hp (T z) (hmaps hz)).comp z (hT z hz)
  have hb : ∀ z ∈ U, ‖fderiv ℝ (p ∘ T) z‖ ≤ K * C := by
    intro z hz
    rw [fderiv_comp z (hp (T z) (hmaps hz)) (hT z hz)]
    calc ‖(fderiv ℝ p (T z)).comp (fderiv ℝ T z)‖
        ≤ ‖fderiv ℝ p (T z)‖ * ‖fderiv ℝ T z‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ K * C := mul_le_mul (hpb _ (hmaps hz)) (hTb z hz) (norm_nonneg _) hK
  have := hU.norm_image_sub_le_of_norm_fderiv_le hd hb hx hxd
  simpa using this
