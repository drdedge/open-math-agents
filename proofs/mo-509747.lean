import OMAStatements.S_mo_509747

private def chartSingleton {α : Type} [TopologicalSpace α] [DiscreteTopology α] (a : α) :
    OpenPartialHomeomorph α (Fin 0 → ℝ) where
  toFun := fun _ => Fin.elim0
  invFun := fun _ => a
  source := {a}
  target := Set.univ
  map_source' := fun _ _ => Set.mem_univ _
  map_target' := fun _ _ => Set.mem_singleton a
  left_inv' := fun _ hx => (Set.mem_singleton_iff.mp hx).symm
  right_inv' := fun y _ => funext fun i => i.elim0
  open_source := isOpen_discrete _
  open_target := isOpen_univ
  continuousOn_toFun := continuous_of_discreteTopology.continuousOn
  continuousOn_invFun := continuous_const.continuousOn

private def chartEmpty {α : Type} [TopologicalSpace α] (a : α) :
    OpenPartialHomeomorph α (Fin 0 → ℝ) where
  toFun := fun _ => Fin.elim0
  invFun := fun _ => a
  source := ∅
  target := ∅
  map_source' := fun _ h => h.elim
  map_target' := fun _ h => h.elim
  left_inv' := fun _ h => h.elim
  right_inv' := fun _ h => h.elim
  open_source := isOpen_empty
  open_target := isOpen_empty
  continuousOn_toFun := continuousOn_empty _
  continuousOn_invFun := continuousOn_empty _

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509747.main) := by
  classical
  intro hall
  let M : unitInterval → Type := fun t => Fin (if t = 0 then 1 else 2)
  letI : ∀ t, TopologicalSpace (M t) := fun _ => ⊥
  have : ∀ t, DiscreteTopology (M t) := fun _ => ⟨rfl⟩
  have : ∀ t, T2Space (M t) := fun _ => inferInstance
  have : ∀ t, SecondCountableTopology (M t) := fun _ => inferInstance
  have : ∀ t, CompactSpace (M t) := fun _ => inferInstance
  let z0 : ∀ t, M t := fun t => ⟨0, by split_ifs <;> omega⟩
  let φ : (t : unitInterval) → Bool → OpenPartialHomeomorph (M t) (Fin 0 → ℝ) := fun t j =>
    match j with
    | false => chartSingleton (z0 t)
    | true =>
      if h : t = 0 then chartEmpty (z0 t)
      else chartSingleton (⟨1, by rw [if_neg h]; omega⟩ : M t)
  have hcover : ∀ t (x : M t), ∃ j : Bool, x ∈ (φ t j).source := by
    intro t x
    by_cases h : t = 0
    · refine ⟨false, ?_⟩
      change x = z0 t
      ext
      have hx : x.val < 1 := by simpa [M, h] using x.isLt
      simp only [z0]
      omega
    · have hx : x.val < 2 := by simpa [M, h] using x.isLt
      by_cases hx0 : x.val = 0
      · refine ⟨false, ?_⟩
        change x = z0 t
        ext
        exact hx0
      · refine ⟨true, ?_⟩
        simp only [φ, dif_neg h, chartSingleton, OpenPartialHomeomorph.mk_coe, Set.mem_singleton_iff]
        ext
        dsimp only
        omega
  have htrans : ∀ i j : Bool,
      let S : Set ((Fin 0 → ℝ) × unitInterval) :=
        {q | q.1 ∈ (φ q.2 j).target ∧ (φ q.2 j).symm q.1 ∈ (φ q.2 i).source}
      IsOpen S ∧ ContinuousOn
        (fun q : (Fin 0 → ℝ) × unitInterval => ((φ q.2 i) ((φ q.2 j).symm q.1), q.2)) S := by
    intro i j
    dsimp only
    have hcont : Continuous
        (fun q : (Fin 0 → ℝ) × unitInterval => ((φ q.2 i) ((φ q.2 j).symm q.1), q.2)) := by
      have heq : (fun q : (Fin 0 → ℝ) × unitInterval => ((φ q.2 i) ((φ q.2 j).symm q.1), q.2)) =
          (fun q => (Fin.elim0, q.2)) := by
        funext ⟨_, t⟩
        exact Prod.ext (funext fun k => k.elim0) rfl
      rw [heq]
      exact continuous_const.prodMk continuous_snd
    refine ⟨?_, hcont.continuousOn⟩
    cases i <;> cases j
    · have hS : {q : (Fin 0 → ℝ) × unitInterval |
          q.1 ∈ (φ q.2 false).target ∧ (φ q.2 false).symm q.1 ∈ (φ q.2 false).source} = Set.univ := by
        ext ⟨y, t⟩
        simp [φ, chartSingleton]
      rw [hS]
      exact isOpen_univ
    · have hS : {q : (Fin 0 → ℝ) × unitInterval |
          q.1 ∈ (φ q.2 true).target ∧ (φ q.2 true).symm q.1 ∈ (φ q.2 false).source} = ∅ := by
        ext ⟨y, t⟩
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨htarg, hsrc⟩
        by_cases h : t = 0
        · simp [φ, dif_pos h, chartEmpty] at htarg
        · simp only [φ, dif_neg h, chartSingleton, Set.mem_singleton_iff, z0] at hsrc
          have hv := congrArg Fin.val hsrc
          simp at hv
      rw [hS]
      exact isOpen_empty
    · have hS : {q : (Fin 0 → ℝ) × unitInterval |
          q.1 ∈ (φ q.2 false).target ∧ (φ q.2 false).symm q.1 ∈ (φ q.2 true).source} = ∅ := by
        ext ⟨y, t⟩
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, hsrc⟩
        by_cases h : t = 0
        · simp [φ, dif_pos h, chartEmpty] at hsrc
        · simp only [φ, dif_neg h, chartSingleton, Set.mem_singleton_iff, z0] at hsrc
          have hv := congrArg Fin.val hsrc
          simp at hv
      rw [hS]
      exact isOpen_empty
    · have hS : {q : (Fin 0 → ℝ) × unitInterval |
          q.1 ∈ (φ q.2 true).target ∧ (φ q.2 true).symm q.1 ∈ (φ q.2 true).source} =
          {q : (Fin 0 → ℝ) × unitInterval | q.2 ≠ 0} := by
        ext ⟨y, t⟩
        simp only [Set.mem_setOf_eq]
        by_cases h : t = 0
        · simp [φ, dif_pos h, chartEmpty, h]
        · simp [φ, dif_neg h, chartSingleton, h]
      rw [hS]
      exact isOpen_ne.preimage continuous_snd
  obtain ⟨e⟩ := hall 0 M Bool φ hcover htrans
  have hc0 : Nat.card (M 0) = 1 := by
    dsimp only [M]; simp
  have hc1 : Nat.card (M 1) = 2 := by
    have h10 : (1 : unitInterval) ≠ 0 := one_ne_zero
    dsimp only [M]; rw [if_neg h10]; simp
  have hnc : Nat.card (M 0) = Nat.card (M 1) := Nat.card_congr e.toEquiv
  omega
