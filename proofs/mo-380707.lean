import OMAStatements.S_mo_380707

theorem OMA.solution : type_of% @OMA.S_mo_380707.main := by
  intro α β hα2 hα_irr heq
  have hβ_ne : β ≠ 0 := by
    intro h0
    rw [h0, div_zero, add_zero, add_zero] at heq
    linarith
  have hβ_neg : β < 0 := by
    by_contra hge
    push Not at hge
    have hpos : 0 < β := lt_of_le_of_ne hge hβ_ne.symm
    have hinv : 0 < 1 / β := one_div_pos.mpr hpos
    linarith
  refine ⟨hβ_neg, ?_⟩
  rintro ⟨q, rfl⟩
  apply hα_irr
  refine ⟨-(q + 1 / q), ?_⟩
  push_cast
  linarith
