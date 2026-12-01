import OMAStatements.S_mo_507706

private lemma char3_val_cases {K : Type*} [Field K] [CharP K 3] {x : K}
    (hx : x ^ 3 - x = 0) : x = 0 ∨ x = 1 ∨ x = 2 := by
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have hfac : x * (x - 1) * (x - 2) = x ^ 3 - x := by
    calc x * (x - 1) * (x - 2) = x ^ 3 - (3 : K) * x ^ 2 + (3 : K) * x - x := by ring
      _ = x ^ 3 - x := by rw [h3]; ring
  rw [← hfac] at hx
  rcases mul_eq_zero.mp hx with h01 | h2
  · rcases mul_eq_zero.mp h01 with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h2))

private lemma char3_two_ne_zero {K : Type*} [Field K] [CharP K 3] : (2 : K) ≠ 0 := by
  intro h
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have h1 : (1 : K) = 0 := by
    have : (1 : K) = (3 : K) - (2 : K) := by norm_num
    rw [this, h3, h, sub_zero]
  exact one_ne_zero h1

private lemma char3_one_ne_two {K : Type*} [Field K] [CharP K 3] : (1 : K) ≠ 2 := by
  intro h
  have h1 : (1 : K) = 0 := by
    have := congrArg (fun z : K => z - 1) h
    have h2 : (2 : K) - 1 = 1 := by ring
    rw [sub_self, h2] at this
    exact this.symm
  exact one_ne_zero h1

theorem OMA.solution : type_of% @OMA.S_mo_507706.main := by
  intro V _ G K _ _
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  constructor
  · rintro ⟨x, hadj, hcube⟩
    classical
    let col : V → Fin 3 := fun v =>
      if x v = 0 then 0 else if x v = 1 then 1 else 2
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    intro u v huv
    have hne : x u ≠ x v := by
      intro heq
      have h0 := hadj u v huv
      rw [heq, sub_self, zero_sub, zero_sub] at h0
      have hpos : (-1 : K) * (-2 : K) = 2 := by ring
      rw [hpos] at h0
      exact char3_two_ne_zero h0
    have hu := char3_val_cases (hcube u)
    have hv := char3_val_cases (hcube v)
    rcases hu with hu0 | hu1 | hu2 <;> rcases hv with hv0 | hv1 | hv2
    · exact absurd (hu0.trans hv0.symm) hne
    · simp [col, hu0, hv1, one_ne_zero]
    · simp [col, hu0, hv2, char3_two_ne_zero, char3_one_ne_two.symm]
    · simp [col, hu1, hv0, one_ne_zero]
    · exact absurd (hu1.trans hv1.symm) hne
    · simp [col, hu1, hv2, one_ne_zero, char3_two_ne_zero, char3_one_ne_two.symm]
    · simp [col, hu2, hv0, char3_two_ne_zero, char3_one_ne_two.symm]
    · simp [col, hu2, hv1, one_ne_zero, char3_two_ne_zero, char3_one_ne_two.symm]
    · exact absurd (hu2.trans hv2.symm) hne
  · rintro ⟨c⟩
    refine ⟨fun v => ((c v).val : K), ?_, ?_⟩
    · intro u v huv
      dsimp only
      have hne : c u ≠ c v := c.valid huv
      generalize hu : c u = a at hne ⊢
      generalize hv : c v = b at hne ⊢
      fin_cases a <;> fin_cases b <;> simp only [Fin.val_mk, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      · exact absurd rfl hne
      · have : (0 : K) - 1 - 2 = -(3 : K) := by ring
        rw [this, h3, neg_zero, mul_zero]
      · have : (0 : K) - 2 - 1 = -(3 : K) := by ring
        rw [this, h3, neg_zero, zero_mul]
      · ring
      · exact absurd rfl hne
      · have : (1 : K) - 2 - 2 = -(3 : K) := by ring
        rw [this, h3, neg_zero, mul_zero]
      · ring
      · ring
      · exact absurd rfl hne
    · intro v
      dsimp only
      generalize hv : c v = a
      fin_cases a <;> simp only [Fin.val_mk, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      · ring
      · ring
      · have : (2 : K) ^ 3 - 2 = 2 * (3 : K) := by ring
        rw [this, h3, mul_zero]
