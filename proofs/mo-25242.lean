import OMAStatements.S_mo_25242
import Mathlib

open OMA.S_mo_25242 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_25242.main) := by
  rintro ⟨r, hr, M, h⟩
  have hc : (0 : ℝ) < r / ((M : ℝ) + 1) := by positivity
  let a : Fin (M + 1) ↪ ℂ := ⟨fun i => ((((i : ℕ) : ℝ) * (r / ((M : ℝ) + 1)) : ℝ) : ℂ), by
    intro i j hij
    have h1 : ((i : ℕ) : ℝ) * (r / ((M : ℝ) + 1)) = ((j : ℕ) : ℝ) * (r / ((M : ℝ) + 1)) :=
      Complex.ofReal_injective hij
    have h2 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := mul_right_cancel₀ hc.ne' h1
    exact Fin.ext (by exact_mod_cast h2)⟩
  have ha : ∀ i, ‖a i‖ < r := by
    intro i
    show ‖((((i : ℕ) : ℝ) * (r / ((M : ℝ) + 1)) : ℝ) : ℂ)‖ < r
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hi : ((i : ℕ) : ℝ) < (M : ℝ) + 1 := by exact_mod_cast i.isLt
    calc ((i : ℕ) : ℝ) * (r / ((M : ℝ) + 1)) < ((M : ℝ) + 1) * (r / ((M : ℝ) + 1)) :=
          mul_lt_mul_of_pos_right hi hc
      _ = r := by field_simp
  let H : ℂ × ℂ → ℂ × ℂ := fun p => (∏ i, (p.1 - a i) - p.1, 0)
  have hH : ∀ p, AnalyticAt ℂ H p := by
    intro p
    have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ => ∏ i, (q.1 - a i)) p :=
      Finset.analyticAt_fun_prod _ (fun i _ => analyticAt_fst.sub analyticAt_const)
    have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ => ∏ i, (q.1 - a i) - q.1) p := h1.sub analyticAt_fst
    exact h2.prod analyticAt_const
  have hz : zeros (fun p => (p.1, 0) + H p) r = ⋃ i, slice r (a i) := by
    ext p
    simp only [zeros, slice, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h4 : ∏ i, (p.1 - a i) = 0 := by
        have := congrArg Prod.fst h3
        simpa [H] using this
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h4
      exact ⟨i, sub_eq_zero.mp hi, h2⟩
    · rintro ⟨i, h1, h2⟩
      refine ⟨by rw [h1]; exact ha i, h2, ?_⟩
      have h4 : ∏ j, (p.1 - a j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr h1)
      ext <;> simp [H, h4]
  have := h H hH (M + 1) a ha hz
  omega
