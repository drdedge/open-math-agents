import OMAStatements.S_arxiv_2407_04837
import Mathlib.Tactic

namespace Proof_arxiv_2407_04837

open OMA.S_arxiv_2407_04837 Metric Filter
open scoped NNReal

lemma homothety_sub (r : ℝ≥0) (p x : Plane) :
    homothety r p x - p = (r : ℝ) • (x - p) := by
  unfold homothety
  module

lemma dist_homothety_self (r : ℝ≥0) (p x : Plane) :
    dist (homothety r p x) p = (r : ℝ) * dist x p := by
  rw [dist_eq_norm, homothety_sub, norm_smul, Real.norm_of_nonneg r.coe_nonneg, dist_eq_norm]

lemma dist_homothety_convex (r : ℝ≥0) (p x y : Plane) :
    dist (homothety r p x) ((r : ℝ) • y + (1 - (r : ℝ)) • p) = (r : ℝ) * dist x y := by
  have hdiff : homothety r p x - ((r : ℝ) • y + (1 - (r : ℝ)) • p) = (r : ℝ) • (x - y) := by
    unfold homothety
    module
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg r.coe_nonneg, dist_eq_norm]

end Proof_arxiv_2407_04837

open Proof_arxiv_2407_04837 OMA.S_arxiv_2407_04837 Metric Filter

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_04837.main := by
  intro n r p C hr hC_comp hC_ne hC_eq
  have hrange_sub : Set.range p ⊆ C := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨c₀, hc₀⟩ := hC_ne
    let f : Plane → Plane := homothety (r i) (p i)
    have hf_mem : ∀ k : ℕ, f^[k] c₀ ∈ C := by
      intro k
      induction k with
      | zero => simpa using hc₀
      | succ k ih =>
        rw [Function.iterate_succ_apply', hC_eq]
        exact Set.mem_iUnion.mpr ⟨i, ⟨f^[k] c₀, ih, rfl⟩⟩
    have hdist_k : ∀ k : ℕ, dist (f^[k] c₀) (p i) = (r i : ℝ) ^ k * dist c₀ (p i) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', dist_homothety_self, ih, pow_succ']
        ring
    have htend : Tendsto (fun k => f^[k] c₀) atTop (nhds (p i)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hpow : Tendsto (fun k : ℕ => (r i : ℝ) ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (r i).coe_nonneg (mod_cast (hr i).2)
      have hmul := hpow.mul_const (dist c₀ (p i))
      simpa only [zero_mul, hdist_k] using hmul
    exact hC_comp.isClosed.mem_of_tendsto htend (Eventually.of_forall hf_mem)
  have hne_fin : Nonempty (Fin n) := by
    obtain ⟨c₀, hc₀⟩ := hC_ne
    rw [hC_eq] at hc₀
    obtain ⟨i, _⟩ := Set.mem_iUnion.mp hc₀
    exact ⟨i⟩
  let K : Set Plane := convexHull ℝ (Set.range p)
  have hK_ne : K.Nonempty := by
    obtain ⟨i⟩ := hne_fin
    exact ⟨p i, subset_convexHull ℝ (Set.range p) ⟨i, rfl⟩⟩
  have hK_closed : IsClosed K := (Set.finite_range p).isClosed_convexHull ℝ
  have hK_conv : Convex ℝ K := convex_convexHull ℝ (Set.range p)
  have hC_sub_K : C ⊆ K := by
    obtain ⟨c_max, hc_max_mem, hc_max⟩ :=
      hC_comp.exists_isMaxOn hC_ne (continuous_infDist_pt K).continuousOn
    have hmax_eq : infDist c_max K = 0 := by
      have hc_max_eq := hc_max_mem
      nth_rw 1 [hC_eq] at hc_max_eq
      obtain ⟨i, c₁, hc₁_mem, hc₁_eq⟩ := Set.mem_iUnion.mp hc_max_eq
      have hri_pos : (0 : ℝ) < (r i : ℝ) := mod_cast (hr i).1
      have hri_lt : (r i : ℝ) < 1 := mod_cast (hr i).2
      have hpi_mem : p i ∈ K := subset_convexHull ℝ (Set.range p) ⟨i, rfl⟩
      have hinf_le : infDist c_max K ≤ (r i : ℝ) * infDist c₁ K := by
        have hstep : (r i : ℝ)⁻¹ * infDist c_max K ≤ infDist c₁ K := by
          refine (le_infDist hK_ne).mpr fun y hy => ?_
          have hz_mem : (r i : ℝ) • y + (1 - (r i : ℝ)) • p i ∈ K := by
            refine hK_conv hy hpi_mem (r i).coe_nonneg (by linarith) (by ring)
          have h1 : infDist c_max K ≤ dist c_max ((r i : ℝ) • y + (1 - (r i : ℝ)) • p i) :=
            infDist_le_dist_of_mem hz_mem
          rw [← hc₁_eq, dist_homothety_convex] at h1
          have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hri_pos.le)
          rw [← mul_assoc, inv_mul_cancel₀ hri_pos.ne', one_mul, hc₁_eq] at hmul
          exact hmul
        have hmul2 := mul_le_mul_of_nonneg_left hstep hri_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hri_pos.ne', one_mul] at hmul2
      have hle_max : infDist c₁ K ≤ infDist c_max K := hc_max hc₁_mem
      have hnn : 0 ≤ infDist c_max K := infDist_nonneg
      nlinarith
    intro x hx
    have hx_le : infDist x K ≤ infDist c_max K := hc_max hx
    have hx_zero : infDist x K = 0 := le_antisymm (hx_le.trans hmax_eq.le) infDist_nonneg
    have hx_cl : x ∈ closure K := (mem_closure_iff_infDist_zero hK_ne).mpr hx_zero
    rwa [hK_closed.closure_eq] at hx_cl
  exact le_antisymm (convexHull_min hC_sub_K hK_conv) (convexHull_mono hrange_sub)
