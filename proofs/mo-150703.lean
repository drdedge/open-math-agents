import OMAStatements.S_mo_150703

theorem OMA.solution : type_of% @OMA.S_mo_150703.main := by
  intro G _ _ _ _
  let := IsTopologicalAddGroup.rightUniformSpace G
  let : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  refine ⟨inferInstance, ?_⟩
  let toFun : UniformSpace.Completion G →+ UniformSpace.Completion (UniformSpace.Completion G) :=
    UniformSpace.Completion.toCompl
  let invFun : UniformSpace.Completion (UniformSpace.Completion G) → UniformSpace.Completion G :=
    UniformSpace.Completion.extension id
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    exact UniformSpace.Completion.extension_coe uniformContinuous_id x
  have hright : Function.RightInverse invFun toFun := by
    intro y
    refine UniformSpace.Completion.induction_on y ?_ ?_
    · exact isClosed_eq
        ((UniformSpace.Completion.continuous_coe _).comp UniformSpace.Completion.continuous_extension)
        continuous_id
    · intro x
      change toFun (invFun (toFun x)) = toFun x
      rw [hleft x]
  let e : UniformSpace.Completion G ≃+ UniformSpace.Completion (UniformSpace.Completion G) :=
    AddEquiv.mk' (Equiv.mk toFun invFun hleft hright) (map_add toFun)
  refine ⟨e, ?_, ?_⟩
  · exact UniformSpace.Completion.continuous_coe _
  · exact UniformSpace.Completion.continuous_extension
