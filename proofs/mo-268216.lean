import OMAStatements.S_mo_268216

theorem OMA.solution : type_of% @OMA.S_mo_268216.main := by
  intro r s hr hs
  let G : SimpleGraph (Fin s × Fin r) :=
    { Adj := fun u v => u.1 ≠ v.1
      symm := ⟨fun _ _ h => Ne.symm h⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  let label : Fin s × Fin r ≃ Fin (r * s) :=
    { toFun := fun p => ⟨p.2.val * s + p.1.val, by
        have h1 := p.1.isLt
        have h2 := p.2.isLt
        calc p.2.val * s + p.1.val < p.2.val * s + s := by omega
          _ = (p.2.val + 1) * s := by ring
          _ ≤ r * s := Nat.mul_le_mul_right s h2⟩
      invFun := fun k =>
        (⟨k.val % s, Nat.mod_lt _ hs⟩, ⟨k.val / s, (Nat.div_lt_iff_lt_mul hs).mpr k.isLt⟩)
      left_inv := fun ⟨i, j⟩ => by
        ext
        · dsimp only
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
        · dsimp only
          rw [Nat.mul_comm j.val s, Nat.mul_add_div hs, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
      right_inv := fun k => by
        ext
        dsimp only
        have := Nat.div_add_mod k.val s
        linarith }
  refine ⟨G, label, ?_, ?_, ?_⟩
  · intro u v
    change u.1 ≠ v.1 ↔ (u.2.val * s + u.1.val) % s ≠ (v.2.val * s + v.1.val) % s
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.1.isLt,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.1.isLt]
    exact ⟨fun h heq => h (Fin.ext heq), fun h heq => h (congrArg Fin.val heq)⟩
  · refine ⟨fun u v => if u.1 = v.1 then (1 : ℝ) else 0, ?_, ?_, ?_⟩
    · intro u v
      by_cases h : u.1 = v.1
      · simp [h]
      · simp [h, Ne.symm h]
    · intro u v hna
      have heq : u.1 = v.1 := by
        by_contra hne
        exact hna hne
      simp [heq]
    · intro x
      have hlhs : (∑ u : Fin s × Fin r, x u * ∑ v : Fin s × Fin r, (if u.1 = v.1 then (1 : ℝ) else 0) * x v) =
          ∑ i : Fin s, (∑ j : Fin r, x (i, j)) ^ 2 := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro i _
        rw [sq, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        rw [Fintype.sum_prod_type]
        simp
      have hrhs : (r : ℝ) * ∑ u : Fin s × Fin r, x u ^ 2 =
          ∑ i : Fin s, (r : ℝ) * ∑ j : Fin r, x (i, j) ^ 2 := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
      rw [hlhs, hrhs]
      apply Finset.sum_le_sum
      intro i _
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r))) (f := fun j => x (i, j))
      simpa using hcs
  · rintro t ⟨M, _, hM1, hquad⟩
    let i₀ : Fin s := ⟨0, hs⟩
    let x : Fin s × Fin r → ℝ := fun u => if u.1 = i₀ then 1 else 0
    have hq := hquad x
    have hlhs : (∑ u : Fin s × Fin r, x u * ∑ v : Fin s × Fin r, M u v * x v) = (r : ℝ) ^ 2 := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ j : Fin r, (∑ v : Fin s × Fin r, M (i₀, j) v * x v) = (r : ℝ) := by
        intro j
        rw [Fintype.sum_prod_type]
        have hall : ∀ j' : Fin r, M (i₀, j) (i₀, j') = 1 := fun j' => hM1 (i₀, j) (i₀, j') (fun h => h rfl)
        simp [x, hall]
      have houter : ∀ i : Fin s, (∑ j : Fin r, x (i, j) * ∑ v : Fin s × Fin r, M (i, j) v * x v) =
          if i = i₀ then (r : ℝ) ^ 2 else 0 := by
        intro i
        by_cases hi : i = i₀
        · subst hi
          simp_rw [hinner]
          simp [x, sq]
        · simp [x, hi]
      simp [houter]
    have hrhs : (∑ u : Fin s × Fin r, x u ^ 2) = (r : ℝ) := by
      rw [Fintype.sum_prod_type]
      simp [x]
    rw [hlhs, hrhs] at hq
    have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    nlinarith
