import OMAStatements.S_arxiv_1910_08260
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

namespace Proof_arxiv_1910_08260

end Proof_arxiv_1910_08260

open Proof_arxiv_1910_08260 Set

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_08260.main := by
  intro x y dx dy t₀ t₁ a b ht ha hb hx₀ hy₀ hx₁ hy₁ hx hy hxneg hypos
  intro Δ α β
  have hx_cont : ContinuousOn x (Icc t₀ t₁) := fun t h => (hx t h).continuousAt.continuousWithinAt
  have hy_cont : ContinuousOn y (Icc t₀ t₁) := fun t h => (hy t h).continuousAt.continuousWithinAt
  have hx_anti : StrictAntiOn x (Icc t₀ t₁) :=
    strictAntiOn_of_deriv_neg (convex_Icc t₀ t₁) hx_cont fun t h =>
      ((hx t (interior_subset h)).deriv.symm ▸ hxneg t (interior_subset h))
  have hy_mono : StrictMonoOn y (Icc t₀ t₁) :=
    strictMonoOn_of_deriv_pos (convex_Icc t₀ t₁) hy_cont fun t h =>
      ((hy t (interior_subset h)).deriv.symm ▸ hypos t (interior_subset h))
  have hΔ_pos : ∀ t ∈ Icc t₀ t₁, 0 < Δ t := by
    intro t htI
    rcases eq_or_lt_of_le htI.1 with rfl | hlt0
    · dsimp only [Δ]
      rw [hx₀, hy₀, mul_zero, sub_zero]
      exact mul_pos ha (hypos t₀ ⟨le_rfl, ht.le⟩)
    · rcases eq_or_lt_of_le htI.2 with rfl | hlt1
      · dsimp only [Δ]
        rw [hx₁, hy₁, zero_mul, zero_sub]
        have := hxneg t htI
        nlinarith
      · have hx_pos : 0 < x t := by
          rw [← hx₁]
          exact hx_anti htI ⟨ht.le, le_rfl⟩ hlt1
        have hy_pos : 0 < y t := by
          rw [← hy₀]
          exact hy_mono ⟨le_rfl, ht.le⟩ htI hlt0
        have hdx := hxneg t htI
        have hdy := hypos t htI
        dsimp only [Δ]
        nlinarith
  have h_eq : EqOn (fun t => (α t + β t) / (α t * β t) * Δ t) (fun t => dy t - dx t)
      (uIcc t₀ t₁) := by
    intro t htI
    rw [uIcc_of_le ht.le] at htI
    have hΔ0 : Δ t ≠ 0 := (hΔ_pos t htI).ne'
    have hdx0 : dx t ≠ 0 := (hxneg t htI).ne
    have hdy0 : dy t ≠ 0 := (hypos t htI).ne'
    dsimp only [α, β]
    field_simp
    ring
  rw [intervalIntegral.integral_congr h_eq]
  have hf_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivAt (fun s => y s - x s) (dy t - dx t) t :=
    fun t htI => (hy t htI).fun_sub (hx t htI)
  have hf_cont : ContinuousOn (fun s => y s - x s) (uIcc t₀ t₁) := by
    rw [uIcc_of_le ht.le]
    exact hy_cont.sub hx_cont
  have hf_int : IntervalIntegrable (fun t => dy t - dx t) MeasureTheory.volume t₀ t₁ := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg hf_cont ?_ ?_
    · intro t htI
      rw [min_eq_left ht.le, max_eq_right ht.le] at htI
      exact hf_deriv t (Ioo_subset_Icc_self htI)
    · intro t htI
      rw [min_eq_left ht.le, max_eq_right ht.le] at htI
      have hsub := Ioo_subset_Icc_self htI
      have hdx := hxneg t hsub
      have hdy := hypos t hsub
      linarith
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le (hy_cont.sub hx_cont)
    (fun t htI => hf_deriv t (Ioo_subset_Icc_self htI)) hf_int
  rw [hftc]
  simp only [Pi.sub_apply, hx₀, hy₀, hx₁, hy₁]
  ring
