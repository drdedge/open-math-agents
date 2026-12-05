import OMAStatements.S_mo_258539
import Mathlib

open MeasureTheory

lemma mo258539_aux {M : Type*} [MeasurableSpace M] (μ : Measure M) (f g : Lp ℝ 2 μ) :
    Integrable (fun y => f y * g y) μ ∧ ∫ y, f y * g y ∂μ = inner ℝ f g := by
  have h : (fun y => inner ℝ (f y) (g y)) = fun y => f y * g y := by
    funext y; simp [mul_comm]
  refine ⟨?_, ?_⟩
  · rw [← h]; exact L2.integrable_inner (𝕜 := ℝ) f g
  · rw [L2.inner_def]
    exact (congrArg (fun F : M → ℝ => ∫ y, F y ∂μ) h).symm

theorem OMA.solution : type_of% @OMA.S_mo_258539.main := by
  intro M _ μ K hK x n c hc V A hV hA
  have hnorm : ∀ a b, ‖K b‖ = ‖K a‖ := by
    intro a b
    obtain ⟨s, h, e⟩ := hK a b
    rw [e]
    exact Lp.norm_compMeasurePreserving _ h
  have h1 : ∀ i t, inner ℝ (K (c i t)) (V i t) = 0 := by
    intro i t
    have hd := (hV i t).inner ℝ (hV i t)
    have hconst : (fun r => inner ℝ (K (c i r)) (K (c i r))) = fun _ : ℝ => ‖K x‖ ^ 2 := by
      funext r
      rw [real_inner_self_eq_norm_sq, hnorm x]
    rw [hconst] at hd
    have h0 := hd.unique (hasDerivAt_const t (‖K x‖ ^ 2))
    rw [real_inner_comm (K (c i t)) (V i t)] at h0
    linarith
  have h2 : ∀ i, inner ℝ (V i 0) (V i 0) = -inner ℝ (K x) (A i) := by
    intro i
    have hd := (hV i 0).inner ℝ (hA i)
    have hconst : (fun r => inner ℝ (K (c i r)) (V i r)) = fun _ : ℝ => (0 : ℝ) := by
      funext r
      exact h1 i r
    rw [hconst] at hd
    have h0 := hd.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    rw [hc i] at h0
    linarith
  have e1 : (fun y => ∑ i, (V i 0 y) ^ 2) = fun y => ∑ i, (V i 0 y * V i 0 y) := by
    funext y
    exact Finset.sum_congr rfl (fun i _ => pow_two _)
  have e2 : (fun y => K x y * (-(∑ i, A i y))) = fun y => ∑ i, -(K x y * A i y) := by
    funext y
    rw [mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
  have hI : ∀ i, Integrable (fun y => -(K x y * A i y)) μ := by
    intro i
    have := ((mo258539_aux μ (K x) (A i)).1).neg
    exact this
  rw [e1, e2, integral_finsetSum _ (fun i _ => (mo258539_aux μ (V i 0) (V i 0)).1),
    integral_finsetSum (f := fun i y => -(K x y * A i y)) _ (fun i _ => hI i)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_neg, (mo258539_aux μ (V i 0) (V i 0)).2, (mo258539_aux μ (K x) (A i)).2, h2 i]
