import OMAStatements.S_oeis_a037109

theorem OMA.solution : type_of% @OMA.S_oeis_a037109.main := by
  refine ⟨fun n => (OMA.S_oeis_a037109.a037109Step)^[n] 3, ⟨rfl, fun n => ?_⟩, ?_⟩
  · exact Function.iterate_succ_apply' _ _ _
  · intro b hb
    funext n
    induction n with
    | zero => exact hb.1
    | succ k ih =>
      rw [hb.2 k, ih]
      exact (Function.iterate_succ_apply' _ _ _).symm
