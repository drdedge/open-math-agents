import OMAStatements.S_arxiv_2003_10911
import Mathlib.Tactic

namespace Proof_arxiv_2003_10911

lemma exp_neg_two_mul_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hpos : 0 < 1 - x := by linarith
  have h1 : (1 - x)⁻¹ = x / (1 - x) + 1 := by
    field_simp
    ring
  have h2 : x / (1 - x) ≤ 2 * x := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have h3 : (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
    calc (1 - x)⁻¹ = x / (1 - x) + 1 := h1
      _ ≤ Real.exp (x / (1 - x)) := Real.add_one_le_exp _
      _ ≤ Real.exp (2 * x) := Real.exp_le_exp.mpr h2
  have hinv := inv_anti₀ (inv_pos.mpr hpos) h3
  rw [inv_inv, ← Real.exp_neg] at hinv
  simpa using hinv

lemma descFactorial_eq_pow_mul_prod (n q : ℕ) (hqn : q ≤ n) (hn : n ≠ 0) :
    (n.descFactorial q : ℝ) = (n : ℝ) ^ q * ∏ i ∈ Finset.range q, (1 - (i : ℝ) / n) := by
  induction q with
  | zero => simp
  | succ k ih =>
    have hkn : k ≤ n := by omega
    have hkr := ih hkn
    rw [Nat.descFactorial_succ, Nat.cast_mul, hkr, Finset.prod_range_succ, pow_succ]
    have hk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hkn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [hk_cast]
    field_simp

end Proof_arxiv_2003_10911

open Proof_arxiv_2003_10911

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10911.main := by
  intro n q hqn
  by_cases hn0 : n = 0
  · subst hn0
    have hq0 : q = 0 := by omega
    subst hq0
    simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hq_le_n : q ≤ n := by omega
    refine ⟨?_, ?_, ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hn_pos.le q)
      have h := Real.add_one_le_exp (-((q : ℝ) ^ 2 / n))
      linarith
    · rw [descFactorial_eq_pow_mul_prod n q hq_le_n hn0]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hn_pos.le q)
      have hterm : ∀ i ∈ Finset.range q,
          Real.exp (-2 * ((i : ℝ) / n)) ≤ 1 - (i : ℝ) / n := by
        intro i hi
        have hiq : i < q := Finset.mem_range.mp hi
        have h0 : 0 ≤ (i : ℝ) / n := div_nonneg (Nat.cast_nonneg i) hn_pos.le
        have h1 : (i : ℝ) / n ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
          exact_mod_cast (by omega : i * 2 ≤ 1 * n)
        exact exp_neg_two_mul_le h0 h1
      have hprod : (∏ i ∈ Finset.range q, Real.exp (-2 * ((i : ℝ) / n))) ≤
          ∏ i ∈ Finset.range q, (1 - (i : ℝ) / n) :=
        Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le) hterm
      refine le_trans ?_ hprod
      rw [← Real.exp_sum]
      refine Real.exp_le_exp.mpr ?_
      have hsum_id : (∑ i ∈ Finset.range q, (i : ℝ)) = (q : ℝ) * ((q : ℝ) - 1) / 2 := by
        have hnat : 2 * ∑ i ∈ Finset.range q, i = q * (q - 1) := by
          rw [Finset.sum_range_id]
          have hdiv : 2 ∣ q * (q - 1) := by
            rcases Nat.even_or_odd q with ⟨m, hm⟩ | ⟨m, hm⟩
            · exact ⟨m * (q - 1), by rw [hm]; ring⟩
            · have : q - 1 = 2 * m := by omega
              exact ⟨q * m, by rw [this]; ring⟩
          exact Nat.mul_div_cancel' hdiv
        have hcast := congrArg (Nat.cast : ℕ → ℝ) hnat
        push_cast at hcast
        cases q with
        | zero => simp
        | succ k =>
          have hsub : ((k + 1 - 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) - 1 := by simp
          rw [hsub] at hcast
          linarith
      have hsum_eq : (∑ i ∈ Finset.range q, (-2 * ((i : ℝ) / n))) =
          -((q : ℝ) * ((q : ℝ) - 1) / n) := by
        have hpull : (∑ i ∈ Finset.range q, (-2 * ((i : ℝ) / n))) =
            (-2 / (n : ℝ)) * ∑ i ∈ Finset.range q, (i : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hpull, hsum_id]
        ring
      rw [hsum_eq]
      have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      have hle_sq : (q : ℝ) * ((q : ℝ) - 1) ≤ (q : ℝ) ^ 2 := by nlinarith
      have := div_le_div_of_nonneg_right hle_sq hn_pos.le
      linarith
    · exact_mod_cast Nat.descFactorial_le_pow n q
