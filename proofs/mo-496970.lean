import OMAStatements.S_mo_496970
import Mathlib

open OMA.S_mo_496970 MeasureTheory Complex

namespace S496970

noncomputable def g (μ ν : ProbabilityMeasure ℝ) (t : ℝ) : ℝ :=
  ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|)

theorem fd_eq (μ ν : ProbabilityMeasure ℝ) : fourierDist μ ν = ⨆ t : ℝ, g μ ν t := rfl

theorem g_nonneg (μ ν : ProbabilityMeasure ℝ) (t : ℝ) : 0 ≤ g μ ν t :=
  div_nonneg (norm_nonneg _) (Real.exp_pos _).le

theorem g_le (μ ν : ProbabilityMeasure ℝ) (t : ℝ) : g μ ν t ≤ 2 := by
  have h1 : ‖charFun (μ : Measure ℝ) t‖ ≤ 1 := norm_charFun_le_one t
  have h2 : ‖charFun (ν : Measure ℝ) t‖ ≤ 1 := norm_charFun_le_one t
  have h3 : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ ≤ 2 := by
    calc _ ≤ ‖charFun (μ : Measure ℝ) t‖ + ‖charFun (ν : Measure ℝ) t‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have h4 : (1 : ℝ) ≤ Real.exp (2 * |t|) := Real.one_le_exp (by positivity)
  exact (div_le_self (norm_nonneg _) h4).trans h3

theorem bdd (μ ν : ProbabilityMeasure ℝ) : BddAbove (Set.range (g μ ν)) :=
  ⟨2, by rintro _ ⟨t, rfl⟩; exact g_le μ ν t⟩

theorem g_le_fd (μ ν : ProbabilityMeasure ℝ) (t : ℝ) : g μ ν t ≤ fourierDist μ ν := by
  rw [fd_eq]; exact le_ciSup (bdd μ ν) t

theorem g_tri (μ ν ξ : ProbabilityMeasure ℝ) (t : ℝ) : g μ ξ t ≤ g μ ν t + g ν ξ t := by
  unfold g
  rw [← add_div]
  exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) (Real.exp_pos _).le

theorem expbound (t : ℝ) (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 2) :
    ‖cexp (t * z * I)‖ ≤ Real.exp (2 * |t|) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have hre : ((t : ℂ) * z * I).re = -(t * z.im) := by simp
  rw [hre]
  have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have h2 : ‖z‖ < 2 := by simpa using hz
  have h3 : -(t * z.im) ≤ |t| * |z.im| := by
    rw [← abs_mul]; exact (neg_le_abs _)
  have h4 : |t| * |z.im| ≤ |t| * 2 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
  linarith

end S496970

open S496970 in
theorem OMA.solution : type_of% @OMA.S_mo_496970.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro μ ν
    exact (g_nonneg μ ν 0).trans (g_le_fd μ ν 0)
  · intro μ ν
    constructor
    · intro h
      suffices hh : (μ : Measure ℝ) = (ν : Measure ℝ) from Subtype.ext hh
      apply Measure.ext_of_charFun
      funext t
      have h1 : g μ ν t ≤ 0 := h ▸ g_le_fd μ ν t
      have h2 : g μ ν t = 0 := le_antisymm h1 (g_nonneg μ ν t)
      unfold g at h2
      rw [div_eq_zero_iff] at h2
      rcases h2 with h2 | h2
      · exact sub_eq_zero.1 (norm_eq_zero.1 h2)
      · exact absurd h2 (Real.exp_pos _).ne'
    · rintro rfl
      rw [fd_eq]
      have : g μ μ = fun _ => 0 := by funext t; simp [g]
      rw [this]
      simp
  · intro μ ν
    rw [fd_eq, fd_eq]
    exact iSup_congr fun t => by unfold g; rw [norm_sub_rev]
  · intro μ ν ξ
    rw [fd_eq μ ξ]
    apply ciSup_le
    intro t
    exact (g_tri μ ν ξ t).trans (add_le_add (g_le_fd μ ν t) (g_le_fd ν ξ t))
  · intro n C μ ν hn hC _ _ hT
    rw [fd_eq]
    apply ciSup_le
    intro t
    have hd : DifferentiableOn ℂ (fun z : ℂ => cexp (t * z * I)) (Metric.ball 0 2) :=
      (by fun_prop : Differentiable ℂ (fun z : ℂ => cexp (t * z * I))).differentiableOn
    have key := hT (fun z : ℂ => cexp (t * z * I)) (Real.exp (2 * |t|)) hd (expbound t)
    have key2 : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ ≤
        C / n * Real.exp (2 * |t|) := by
      rw [charFun_apply_real, charFun_apply_real]
      exact key
    unfold g
    rw [div_le_iff₀ (Real.exp_pos _)]
    exact key2
