import OMAStatements.S_mo_442523

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_442523.main := by
  intro a b N L ε ha hb hε
  refine ⟨C a + C b * X, ?_, ?_, ?_⟩
  · intro x
    simp [hε]
  · intro j hj
    rw [coeff_add, coeff_C, if_neg (by omega), zero_add, coeff_C_mul_X]
    split_ifs with h
    · omega
    · rfl
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [coeff_add, coeff_C_mul_X, coeff_C,
      (by decide : (1 : ℕ) ≠ 0), (by decide : (0 : ℕ) ≠ 1), ↓reduceIte, zero_add, add_zero]
    linarith
