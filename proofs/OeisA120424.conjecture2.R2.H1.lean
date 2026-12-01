import OMAReductions.R_OeisA120424_conjecture2_R2

theorem OMA.solution : OMA.R_OeisA120424_conjecture2_R2.H1 := by
  intro M hM
  exact ⟨14, hM, le_rfl, by decide +kernel⟩
