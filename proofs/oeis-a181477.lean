import OMAStatements.S_oeis_a181477

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a181477.main) := by
  intro h
  have h1 : OMA.S_oeis_a181477.a (1 - 1) = OMA.S_oeis_a181477.monomials 1 := h 1 (by decide)
  revert h1
  decide
