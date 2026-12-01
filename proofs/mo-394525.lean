import OMAStatements.S_mo_394525

theorem OMA.solution : type_of% @OMA.S_mo_394525.main := by
  classical
  intro X G K _ _ _ _
  let q : X → Quotient (MulAction.orbitRel K (Quotient (MulAction.orbitRel G X))) :=
    fun x => Quotient.mk (MulAction.orbitRel K (Quotient (MulAction.orbitRel G X)))
      (Quotient.mk (MulAction.orbitRel G X) x)
  let H : Subgroup (Equiv.Perm X) :=
    { carrier := {σ : Equiv.Perm X | ∀ z : X, q (σ z) = q z}
      mul_mem' := fun {σ τ} hσ hτ z => by
        change q (σ (τ z)) = q z
        rw [hσ (τ z), hτ z]
      one_mem' := fun z => rfl
      inv_mem' := fun {σ} hσ z => by
        have := hσ (σ⁻¹ z)
        simpa using this.symm }
  refine ⟨H, fun x y => ?_⟩
  constructor
  · rintro ⟨⟨σ, hσ⟩, hxy⟩
    change q x = q y
    rw [← hxy]
    exact (hσ x).symm
  · intro hqxy
    have hswap : Equiv.swap x y ∈ H := by
      intro z
      by_cases hzx : z = x
      · subst hzx
        simp only [Equiv.swap_apply_left]
        exact hqxy.symm
      · by_cases hzy : z = y
        · subst hzy
          simp only [Equiv.swap_apply_right]
          exact hqxy
        · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
    exact ⟨⟨Equiv.swap x y, hswap⟩, Equiv.swap_apply_left x y⟩
