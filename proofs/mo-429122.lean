import OMAStatements.S_mo_429122

theorem OMA.solution : type_of% @OMA.S_mo_429122.main := by
  intro f hsurj hderiv
  have hdiff : Differentiable ℝ f := fun x => by
    by_contra hnd
    have h0 := deriv_zero_of_not_differentiableAt hnd
    linarith [hderiv x]
  have hsm : StrictMono f := strictMono_of_deriv_pos hderiv
  exact ⟨hsm.injective, hsurj⟩
