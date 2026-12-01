import OMAStatements.S_mo_25053

open OMA.S_mo_25053 MeasureTheory Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_25053.main) := by
  intro h
  have hrat : ∃ q : ℚ, (0 : AddCircle (1 : ℝ)) - 0 = ((q : ℝ) : AddCircle (1 : ℝ)) :=
    ⟨0, by simp⟩
  obtain ⟨f, _, hnot⟩ := h 1 le_rfl 0 0 hrat
  apply hnot
  have hTid : T 0 0 = id := by
    funext g x
    simp [T]
  have hiter : ∀ n : ℕ, (T 0 0)^[n] f = f := by
    intro n
    rw [hTid, Function.iterate_id]
    rfl
  exact Eventually.of_forall fun x => ⟨f x, by simpa [hiter] using tendsto_const_nhds⟩
