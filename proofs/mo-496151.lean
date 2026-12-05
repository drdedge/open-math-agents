import OMAStatements.S_mo_496151

theorem OMA.solution : type_of% @OMA.S_mo_496151.main := by
  intro α f hf
  obtain ⟨a, ha⟩ := hf {x | x ∉ f x}
  have h : a ∈ f a ↔ a ∉ f a := by
    conv_lhs => rw [ha]
    rfl
  exact (h.mp (h.mpr (fun p => h.mp p p))) (h.mpr (fun p => h.mp p p))
