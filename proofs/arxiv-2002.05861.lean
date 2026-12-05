import OMAStatements.S_arxiv_2002_05861
import Mathlib.Tactic

namespace Proof_arxiv_2002_05861

open OMA.S_arxiv_2002_05861

lemma denominator_eq_sum {l : ℕ} (x : Fin (l + 1) → ℝ) (u : ℝ) :
    denominator x u =
      ∑ s ∈ (Finset.univ : Finset (Fin (l + 1))).powerset,
        (∏ i ∈ s, -x i) * u ^ s.card := by
  unfold denominator
  have heq : (∏ i : Fin (l + 1), (1 - x i * u)) =
      ∏ i ∈ (Finset.univ : Finset (Fin (l + 1))), (1 + (-x i) * u) := by
    refine Finset.prod_congr rfl fun i _ => by ring
  rw [heq, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]

end Proof_arxiv_2002_05861

open Proof_arxiv_2002_05861 OMA.S_arxiv_2002_05861

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_05861.main := by
  intro l x t _ ht hDt
  let P : Finset (Finset (Fin (l + 1))) := (Finset.univ : Finset (Fin (l + 1))).powerset
  let D' : ℝ :=
    ∑ s ∈ P, (∏ i ∈ s, -x i) * ((s.card : ℝ) * t ^ (s.card - 1))
  have hd_sum : HasDerivAt
      (fun u => ∑ s ∈ P, (∏ i ∈ s, -x i) * u ^ s.card) D' t := by
    refine HasDerivAt.fun_sum fun s _ => ?_
    exact (hasDerivAt_pow s.card t).const_mul _
  have hd_D : HasDerivAt (denominator x) D' t := by
    have hfun : denominator x = fun u => ∑ s ∈ P, (∏ i ∈ s, -x i) * u ^ s.card :=
      funext (denominator_eq_sum x)
    rwa [hfun]
  have hd_param : HasDerivAt (parameter x)
      ((-1 * denominator x t - (-t) * D') / denominator x t ^ 2) t := by
    have hnum : HasDerivAt (fun u : ℝ => -u) (-1) t := (hasDerivAt_id t).fun_neg
    exact hnum.fun_div hd_D hDt
  have hderiv : deriv (parameter x) t =
      (t * D' - denominator x t) / denominator x t ^ 2 := by
    rw [hd_param.deriv]
    ring
  have hlhs : -((parameter x t / t) ^ 2)⁻¹ * deriv (parameter x) t =
      denominator x t - t * D' := by
    rw [hderiv]
    unfold parameter
    field_simp
    ring
  rw [hlhs, denominator_eq_sum x t]
  change (∑ s ∈ P, (∏ i ∈ s, -x i) * t ^ s.card) -
      t * ∑ s ∈ P, (∏ i ∈ s, -x i) * ((s.card : ℝ) * t ^ (s.card - 1)) =
    ∑ s ∈ P, (1 - (s.card : ℝ)) * ((∏ i ∈ s, -x i) * t ^ s.card)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  cases hcard : s.card with
  | zero =>
    simp
  | succ k =>
    rw [Nat.succ_sub_one, pow_succ']
    ring
