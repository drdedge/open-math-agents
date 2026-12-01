import OMAStatements.S_mo_360112
import Mathlib

namespace OMA_mo_360112

open OMA.S_mo_360112

private noncomputable def f (z : ℂ) : ℂ :=
  Complex.exp (-1 / (2 - z))

private lemma two_sub_ne_zero {z : ℂ} (hz : ‖z‖ < 3 / 2) : (2 : ℂ) - z ≠ 0 := by
  intro h
  have hz2 : z = 2 := (sub_eq_zero.mp h).symm
  rw [hz2] at hz
  norm_num at hz

private lemma hasDerivAt_f {z : ℂ} (hz : (2 : ℂ) - z ≠ 0) :
    HasDerivAt f (-(1 / (2 - z) ^ 2) * f z) z := by
  have h1 : HasDerivAt (fun w : ℂ => (2 : ℂ) - w) (-1) z := by
    simpa using (hasDerivAt_const z (2 : ℂ)).fun_sub (hasDerivAt_id z)
  have h2 : HasDerivAt (fun w : ℂ => (2 - w)⁻¹) (1 / (2 - z) ^ 2) z := by
    simpa [neg_neg, one_div] using h1.fun_inv hz
  have h3 : HasDerivAt (fun w : ℂ => -1 / (2 - w)) (-(1 / (2 - z) ^ 2)) z := by
    have hfun : (fun w : ℂ => -1 / (2 - w)) = fun w => -((2 - w)⁻¹) := funext fun w => by ring
    rw [hfun]
    exact h2.fun_neg
  have h4 := h3.cexp
  rw [mul_comm] at h4
  exact h4

private lemma E_eq_mk (θ : ℝ) : E θ = ⟨Real.cos θ, Real.sin θ⟩ := by
  rw [E, Complex.exp_mul_I]
  apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma norm_f_E (θ : ℝ) :
    ‖f (E θ)‖ = Real.exp (-(2 - Real.cos θ) / (5 - 4 * Real.cos θ)) := by
  rw [f, Complex.norm_exp]
  congr 1
  have hE := E_eq_mk θ
  have hnormSq : Complex.normSq ((2 : ℂ) - E θ) = 5 - 4 * Real.cos θ := by
    rw [hE, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im,
      show (2 : ℂ).re = 2 by rfl, show (2 : ℂ).im = 0 by rfl, zero_sub, neg_mul_neg]
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith
  rw [neg_div, Complex.neg_re, Complex.div_re, hnormSq]
  rw [hE]
  simp only [Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im,
    show (2 : ℂ).re = 2 by rfl, show (2 : ℂ).im = 0 by rfl]
  ring

private lemma re_logderiv_E (θ : ℝ) :
    (E θ * (-(1 / (2 - E θ) ^ 2))).re =
      (4 - 5 * Real.cos θ) / (5 - 4 * Real.cos θ) ^ 2 := by
  have hE := E_eq_mk θ
  have hnormSq : Complex.normSq ((2 : ℂ) - E θ) = 5 - 4 * Real.cos θ := by
    rw [hE, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im,
      show (2 : ℂ).re = 2 by rfl, show (2 : ℂ).im = 0 by rfl, zero_sub, neg_mul_neg]
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith
  have hnormSq2 : Complex.normSq ((2 - E θ) ^ 2) = (5 - 4 * Real.cos θ) ^ 2 := by
    rw [map_pow, hnormSq]
  have hrew : E θ * (-(1 / (2 - E θ) ^ 2)) = (-E θ) / (2 - E θ) ^ 2 := by ring
  rw [hrew, Complex.div_re, hnormSq2, ← add_div]
  congr 1
  rw [hE]
  simp only [pow_two, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, show (2 : ℂ).re = 2 by rfl, show (2 : ℂ).im = 0 by rfl]
  have hcs := Real.cos_sq_add_sin_sq θ
  linear_combination (4 - Real.cos θ) * hcs

end OMA_mo_360112

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360112.main) := by
  intro hmain
  open OMA.S_mo_360112 OMA_mo_360112 in
  have hdiff : ∃ R : ℝ, 1 < R ∧ DifferentiableOn ℂ f (Metric.ball 0 R) := by
    refine ⟨3 / 2, by norm_num, fun z hz => ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact (hasDerivAt_f (two_sub_ne_zero hz)).differentiableAt.differentiableWithinAt
  have hne : ∀ z : ℂ, ‖z‖ ≤ 1 → f z ≠ 0 := fun z _ => Complex.exp_ne_zero _
  have hE_norm : ∀ θ : ℝ, ‖E θ‖ = 1 := fun θ => by
    rw [E, Complex.norm_exp_ofReal_mul_I]
  have htwo_E : ∀ θ : ℝ, (2 : ℂ) - E θ ≠ 0 := fun θ =>
    two_sub_ne_zero (by rw [hE_norm θ]; norm_num)
  have hderiv_E : ∀ θ : ℝ, deriv f (E θ) = -(1 / (2 - E θ) ^ 2) * f (E θ) := fun θ =>
    (hasDerivAt_f (htwo_E θ)).deriv
  have hlog_E : ∀ θ : ℝ, E θ * deriv f (E θ) / f (E θ) = E θ * (-(1 / (2 - E θ) ^ 2)) := fun θ => by
    rw [hderiv_E θ]
    have hf0 : f (E θ) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hf0]
  have hmax : ∀ θ : ℝ, ‖f (E θ)‖ ≤ ‖f (E Real.pi)‖ := fun θ => by
    rw [norm_f_E θ, norm_f_E Real.pi, Real.cos_pi]
    apply Real.exp_le_exp.mpr
    have hc1 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    have hc2 : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hden : 0 < 5 - 4 * Real.cos θ := by linarith
    rw [div_le_div_iff₀ hden (by norm_num)]
    linarith
  have hEpi : E Real.pi = -1 := by
    rw [E, Complex.exp_pi_mul_I]
  have hlog_pi : E Real.pi * deriv f (E Real.pi) / f (E Real.pi) = 1 / 9 := by
    rw [hlog_E Real.pi, hEpi]
    norm_num
  have him : (E Real.pi * deriv f (E Real.pi) / f (E Real.pi)).im = 0 := by
    rw [hlog_pi]; norm_num
  have hre : 0 ≤ (E Real.pi * deriv f (E Real.pi) / f (E Real.pi)).re := by
    rw [hlog_pi]; norm_num
  have hbound : ∀ θ : ℝ, (E θ * deriv f (E θ) / f (E θ)).re ≤ 1 / 4 := fun θ => by
    rw [hlog_E θ, re_logderiv_E θ]
    have hc : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hbase : 0 < 5 - 4 * Real.cos θ := by linarith
    have hden : 0 < (5 - 4 * Real.cos θ) ^ 2 := by positivity
    rw [div_le_div_iff₀ hden (by norm_num)]
    nlinarith [sq_nonneg (4 * Real.cos θ - 5 / 2)]
  have hineq := hmain f Real.pi (1 / 4) hdiff hne hmax (by norm_num) him hre hbound 0
  have hE0 : E 0 = 1 := by simp [E]
  have hd0 : ‖deriv f (E 0)‖ = Real.exp (-1) := by
    rw [hderiv_E 0, hE0]
    have h1 : -(1 / ((2 : ℂ) - 1) ^ 2) = -1 := by norm_num
    rw [h1, neg_one_mul, norm_neg, f]
    have h2 : (-1 : ℂ) / (2 - 1) = (-1 : ℝ) := by norm_num
    rw [h2, Complex.norm_exp_ofReal]
  have hfpi : ‖f (E Real.pi)‖ = Real.exp (-1 / 3) := by
    rw [norm_f_E Real.pi, Real.cos_pi]
    norm_num
  rw [hd0, hfpi] at hineq
  have hexp_lt : Real.exp (2 / 3) < 4 := by
    have h1 : Real.exp (2 / 3) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
    have h2 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hmul : Real.exp (-1) * Real.exp (1) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hprod : Real.exp (-1 / 3) = Real.exp (-1) * Real.exp (2 / 3) := by
    rw [← Real.exp_add]; norm_num
  rw [hprod] at hineq
  have hpos : 0 < Real.exp (-1) := Real.exp_pos _
  nlinarith
