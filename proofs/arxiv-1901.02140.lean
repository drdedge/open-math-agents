import OMAStatements.S_arxiv_1901_02140
import Mathlib.Tactic

namespace Proof_arxiv_1901_02140

open OMA.S_arxiv_1901_02140

end Proof_arxiv_1901_02140

open Proof_arxiv_1901_02140 OMA.S_arxiv_1901_02140

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_02140.main := by
  intro r d t m μ hr hμ hd ht _ hline hquad
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have hr' : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hμ_pos : 0 < μ := lt_of_le_of_lt (Real.sqrt_nonneg _) hμ
  have hμ_sq_gt : (r : ℝ) < μ ^ 2 := by
    have h0 : 0 ≤ Real.sqrt (r : ℝ) := Real.sqrt_nonneg _
    have hsq : Real.sqrt (r : ℝ) ^ 2 < μ ^ 2 := by nlinarith
    rwa [Real.sq_sqrt hr_pos.le] at hsq
  let S : ℝ := ∑ i : Fin r, (m i : ℝ)
  let avg : ℝ := S / (r : ℝ)
  have havg_nn : 0 ≤ avg := by
    apply div_nonneg
    · exact Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
    · exact hr_pos.le
  refine ⟨ht1, havg_nn, ?_⟩
  have hcs : S ^ 2 ≤ (r : ℝ) * ∑ i : Fin r, (m i : ℝ) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r))) (f := fun i => (m i : ℝ))
    simpa [S] using h
  have hsum_quad : (r : ℝ) * avg ^ 2 + (r : ℝ) * avg ≤ ∑ i : Fin r, (m i : ℝ) * ((m i : ℝ) + 1) := by
    have hsplit : ∑ i : Fin r, (m i : ℝ) * ((m i : ℝ) + 1) = (∑ i : Fin r, (m i : ℝ) ^ 2) + S := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib, sq, S]
    have hr_avg : (r : ℝ) * avg = S := mul_div_cancel₀ S hr_pos.ne'
    have hmul : (r : ℝ) * ((r : ℝ) * avg ^ 2 + (r : ℝ) * avg) ≤
        (r : ℝ) * ∑ i : Fin r, (m i : ℝ) * ((m i : ℝ) + 1) := by
      rw [hsplit]
      have h1 : (r : ℝ) * ((r : ℝ) * avg ^ 2 + (r : ℝ) * avg) = S ^ 2 + (r : ℝ) * S := by
        calc (r : ℝ) * ((r : ℝ) * avg ^ 2 + (r : ℝ) * avg)
            = ((r : ℝ) * avg) ^ 2 + (r : ℝ) * ((r : ℝ) * avg) := by ring
          _ = S ^ 2 + (r : ℝ) * S := by rw [hr_avg]
      rw [h1]
      linarith
    exact le_of_mul_le_mul_left hmul hr_pos
  have hstrict : (t : ℝ) * ((t : ℝ) + 1) - 4 <
      ((d : ℝ) + 2) * ((d : ℝ) + 1) - ((r : ℝ) * avg ^ 2 + (r : ℝ) * avg) := by
    have hmax : (t : ℝ) * ((t : ℝ) + 1) - 4 ≤ max ((t : ℝ) * ((t : ℝ) + 1) - 4) 0 := le_max_left _ _
    linarith
  have hd_le : (d : ℝ) ≤ ((r : ℝ) * avg + (t : ℝ) * Real.sqrt (μ ^ 2 - r)) / μ := by
    have h1 : μ * (d : ℝ) - S ≤ (t : ℝ) * Real.sqrt (μ ^ 2 - r) := by
      have h0 := (div_le_iff₀ ht_pos).mp hline
      change μ * (d : ℝ) - S ≤ Real.sqrt (μ ^ 2 - r) * (t : ℝ) at h0
      linarith
    have h2 : (r : ℝ) * avg = S := mul_div_cancel₀ S hr_pos.ne'
    exact (le_div_iff₀' hμ_pos).mpr (by linarith)
  let U : ℝ := ((r : ℝ) * avg + (t : ℝ) * Real.sqrt (μ ^ 2 - r)) / μ
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hU_mono : ((d : ℝ) + 2) * ((d : ℝ) + 1) ≤ (U + 2) * (U + 1) := by
    have hle : (d : ℝ) ≤ U := hd_le
    nlinarith
  have hsq_root : Real.sqrt (μ ^ 2 - r) ^ 2 = μ ^ 2 - r := Real.sq_sqrt (by linarith)
  have hU2 : U ^ 2 = ((r : ℝ) ^ 2 / μ ^ 2) * avg ^ 2 +
      2 * (r : ℝ) * Real.sqrt (μ ^ 2 - r) / μ ^ 2 * avg * (t : ℝ) +
      ((μ ^ 2 - r) / μ ^ 2) * (t : ℝ) ^ 2 := by
    unfold U
    rw [div_pow, add_sq, mul_pow, mul_pow, hsq_root]
    ring
  have hU_comb : (U + 2) * (U + 1) - ((t : ℝ) * ((t : ℝ) + 1) - 4) -
      ((r : ℝ) * avg ^ 2 + (r : ℝ) * avg) = quadratic r μ avg t := by
    have hlin : (U + 2) * (U + 1) = U ^ 2 + 3 * U + 2 := by ring
    rw [hlin, hU2]
    unfold quadratic U
    have hμ0 : μ ≠ 0 := hμ_pos.ne'
    field_simp
    ring
  linarith
