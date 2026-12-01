import OMAStatements.S_mo_242765

open Polynomial OMA.S_mo_242765

theorem OMA.solution : type_of% @OMA.S_mo_242765.main := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => simp [gauss]
    | succ k =>
      have hempty : (Finset.range 0).powersetCard (k + 1) = ∅ := by
        ext S
        simp only [Finset.mem_powersetCard, Finset.range_zero, Finset.subset_empty,
          Finset.notMem_empty, iff_false, not_and]
        rintro rfl
        simp
      rw [hempty]
      simp [gauss]
  | succ n ih =>
    intro k
    cases k with
    | zero => simp [gauss]
    | succ k =>
      have hpart : (Finset.range (n + 1)).powersetCard (k + 1) =
          ((Finset.range n).powersetCard k).image (fun T => insert 0 (T.image (· + 1))) ∪
          ((Finset.range n).powersetCard (k + 1)).image (fun T => T.image (· + 1)) := by
        ext S
        simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image,
          Finset.subset_iff, Finset.mem_range]
        constructor
        · rintro ⟨hsub, hcard⟩
          by_cases h0 : 0 ∈ S
          · left
            let T := (S.erase 0).image (· - 1)
            refine ⟨T, ⟨?_, ?_⟩, ?_⟩
            · intro j hj
              rw [Finset.mem_image] at hj
              obtain ⟨x, hx, rfl⟩ := hj
              have hxS : x ∈ S := Finset.mem_of_mem_erase hx
              have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
              have hxn : x < n + 1 := hsub hxS
              omega
            · have hinj : Set.InjOn (· - 1) (S.erase 0 : Set ℕ) := by
                intro a ha b hb hab
                have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
                have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
                dsimp only at hab; omega
              rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem h0, hcard]
              omega
            · ext x
              simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
              constructor
              · rintro (rfl | ⟨y, ⟨z, ⟨hz0, hzS⟩, rfl⟩, rfl⟩)
                · exact h0
                · rwa [Nat.sub_add_cancel (by omega)]
              · intro hxS
                by_cases hx0 : x = 0
                · exact Or.inl hx0
                · right
                  exact ⟨x - 1, ⟨x, ⟨hx0, hxS⟩, rfl⟩, Nat.sub_add_cancel (by omega)⟩
          · right
            let T := S.image (· - 1)
            refine ⟨T, ⟨?_, ?_⟩, ?_⟩
            · intro j hj
              rw [Finset.mem_image] at hj
              obtain ⟨x, hxS, rfl⟩ := hj
              have hx0 : x ≠ 0 := fun h => h0 (h ▸ hxS)
              have hxn : x < n + 1 := hsub hxS
              omega
            · have hinj : Set.InjOn (· - 1) (S : Set ℕ) := by
                intro a ha b hb hab
                have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
                have hb0 : b ≠ 0 := fun h => h0 (h ▸ hb)
                dsimp only at hab; omega
              rw [Finset.card_image_of_injOn hinj, hcard]
            · ext x
              simp only [T, Finset.mem_image]
              constructor
              · rintro ⟨y, ⟨z, hzS, rfl⟩, rfl⟩
                have hz0 : z ≠ 0 := fun h => h0 (h ▸ hzS)
                rwa [Nat.sub_add_cancel (by omega)]
              · intro hxS
                have hx0 : x ≠ 0 := fun h => h0 (h ▸ hxS)
                exact ⟨x - 1, ⟨x, hxS, rfl⟩, Nat.sub_add_cancel (by omega)⟩
        · rintro (⟨T, ⟨hTsub, hTcard⟩, rfl⟩ | ⟨T, ⟨hTsub, hTcard⟩, rfl⟩)
          · refine ⟨?_, ?_⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · omega
              · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx'
                have := hTsub hj; omega
            · have h0not : 0 ∉ T.image (· + 1) := by simp
              rw [Finset.card_insert_of_notMem h0not,
                  Finset.card_image_of_injective _ (fun a b h => by omega), hTcard]
          · refine ⟨?_, ?_⟩
            · intro x hx
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
              have := hTsub hj; omega
            · rw [Finset.card_image_of_injective _ (fun a b h => by omega), hTcard]
      have hdisj : Disjoint
          (((Finset.range n).powersetCard k).image (fun T => insert 0 (T.image (· + 1))))
          (((Finset.range n).powersetCard (k + 1)).image (fun T => T.image (· + 1))) := by
        rw [Finset.disjoint_left]
        intro S hS1 hS2
        obtain ⟨T1, _, rfl⟩ := Finset.mem_image.mp hS1
        obtain ⟨T2, _, hEq⟩ := Finset.mem_image.mp hS2
        have h0in : 0 ∈ T2.image (· + 1) := hEq ▸ Finset.mem_insert_self 0 _
        simp at h0in
      have hinj1 : Set.InjOn (fun T : Finset ℕ => insert 0 (T.image (· + 1)))
          ((Finset.range n).powersetCard k : Set (Finset ℕ)) := by
        intro T1 _ T2 _ hEq
        ext j
        have := Finset.ext_iff.mp hEq (j + 1)
        simp only [Finset.mem_insert, Finset.mem_image, Nat.succ_ne_zero, false_or] at this
        simpa using this
      have hinj2 : Set.InjOn (fun T : Finset ℕ => T.image (· + 1))
          ((Finset.range n).powersetCard (k + 1) : Set (Finset ℕ)) := by
        intro T1 _ T2 _ hEq
        ext j
        have := Finset.ext_iff.mp hEq (j + 1)
        simp only [Finset.mem_image] at this
        simpa using this
      rw [hpart, Finset.sum_union hdisj, Finset.sum_image hinj1, Finset.sum_image hinj2]
      have hsum1 : ∑ T ∈ (Finset.range n).powersetCard k,
          (X : ℤ[X]) ^ (∑ i ∈ insert 0 (T.image (· + 1)), i) =
          X ^ k * ∑ T ∈ (Finset.range n).powersetCard k, (X : ℤ[X]) ^ (∑ i ∈ T, i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTcard : T.card = k := (Finset.mem_powersetCard.mp hT).2
        have h0not : 0 ∉ T.image (· + 1) := by simp
        rw [Finset.sum_insert h0not, zero_add,
            Finset.sum_image (fun a _ b _ h => by omega), Finset.sum_add_distrib,
            Finset.sum_const, smul_eq_mul, mul_one, hTcard, pow_add, mul_comm]
      have hsum2 : ∑ T ∈ (Finset.range n).powersetCard (k + 1),
          (X : ℤ[X]) ^ (∑ i ∈ T.image (· + 1), i) =
          X ^ (k + 1) * ∑ T ∈ (Finset.range n).powersetCard (k + 1), (X : ℤ[X]) ^ (∑ i ∈ T, i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTcard : T.card = k + 1 := (Finset.mem_powersetCard.mp hT).2
        rw [Finset.sum_image (fun a _ b _ h => by omega), Finset.sum_add_distrib,
            Finset.sum_const, smul_eq_mul, mul_one, hTcard, pow_add, mul_comm]
      rw [hsum1, hsum2, ih k, ih (k + 1)]
      have hch : (k + 1).choose 2 = k.choose 2 + k := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      simp only [gauss]
      rw [hch, pow_add]
      ring
