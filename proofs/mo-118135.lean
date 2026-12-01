import OMAStatements.S_mo_118135

open OMA.S_mo_118135 Finset

private lemma sum_powerset_neg_one_pow_card {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ C ∈ S.powerset, (-1 : ℤ) ^ C.card = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
    rw [if_neg hne, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h1 : ∀ x ∈ s.powerset, (-1 : ℤ) ^ (insert a x).card = -((-1 : ℤ) ^ x.card) := by
          intro x hx
          have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
          rw [Finset.card_insert_of_notMem hax, pow_succ]
          ring
        rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib]
        ring
      · intro x hx y hy hxy
        have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
        have := congrArg (fun t => t.erase a) hxy
        simpa [Finset.erase_insert hax, Finset.erase_insert hay] using this
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx2
      obtain ⟨y, _, rfl⟩ := hx2
      exact ha (Finset.mem_powerset.mp hx1 (Finset.mem_insert_self a y))

theorem OMA.solution : type_of% @OMA.S_mo_118135.main := by
  classical
  intro n d k m _hd _hk
  have hexact : ∀ B : Finset (V n),
      exactCount n d m B =
        (((flats n d).powersetCard m).filter fun H => univ \ H.biUnion id = B).card := by
    intro B
    unfold exactCount
    have hchoose : ∀ C : Finset (V n),
        ((avoid n d (B ∪ C)).card.choose m : ℤ) =
          ∑ H ∈ (flats n d).powersetCard m,
            if B ∪ C ⊆ univ \ H.biUnion id then (1 : ℤ) else 0 := by
      intro C
      rw [← Finset.card_powersetCard, Finset.sum_boole]
      congr 2
      ext H
      simp only [Finset.mem_powersetCard, Finset.mem_filter, avoid, Finset.subset_iff,
        Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq, not_exists]
      constructor
      · rintro ⟨hH, hcard⟩
        refine ⟨⟨fun F hF => (hH hF).1, hcard⟩, fun x hx F hF => ?_⟩
        exact Finset.disjoint_right.mp (hH hF.1).2 hx hF.2
      · rintro ⟨⟨hH, hcard⟩, hsub⟩
        refine ⟨fun F hF => ⟨hH hF, Finset.disjoint_right.mpr fun x hx hxF => hsub hx F ⟨hF, hxF⟩⟩, hcard⟩
    simp_rw [hchoose, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ H ∈ (flats n d).powersetCard m,
        (∑ C ∈ (univ \ B).powerset,
          (-1 : ℤ) ^ C.card * (if B ∪ C ⊆ univ \ H.biUnion id then (1 : ℤ) else 0)) =
        if univ \ H.biUnion id = B then (1 : ℤ) else 0 := by
      intro H _
      set U := univ \ H.biUnion id
      by_cases hBU : B ⊆ U
      · have hfilt : ∀ C ∈ (univ \ B).powerset,
            (-1 : ℤ) ^ C.card * (if B ∪ C ⊆ U then (1 : ℤ) else 0) =
            if C ∈ (U \ B).powerset then (-1 : ℤ) ^ C.card else 0 := by
          intro C hC
          have hiff : B ∪ C ⊆ U ↔ C ∈ (U \ B).powerset := by
            rw [Finset.mem_powerset, Finset.union_subset_iff]
            have hCB : C ⊆ univ \ B := Finset.mem_powerset.mp hC
            constructor
            · rintro ⟨_, hCU⟩ x hx
              exact Finset.mem_sdiff.mpr ⟨hCU hx, (Finset.mem_sdiff.mp (hCB hx)).2⟩
            · intro hC'
              exact ⟨hBU, fun x hx => (Finset.mem_sdiff.mp (hC' hx)).1⟩
          by_cases hc : B ∪ C ⊆ U
          · rw [if_pos hc, if_pos (hiff.mp hc), mul_one]
          · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h)), mul_zero]
        rw [Finset.sum_congr rfl hfilt, ← Finset.sum_filter]
        have hfset : ((univ \ B).powerset.filter fun C => C ∈ (U \ B).powerset) = (U \ B).powerset := by
          ext C
          simp only [Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
          intro hC x hx
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp (hC hx)).2⟩
        rw [hfset, Finset.sum_powerset_neg_one_pow_card]
        have heq_iff : U \ B = ∅ ↔ U = B := by
          rw [Finset.sdiff_eq_empty_iff_subset]
          exact ⟨fun h => Finset.Subset.antisymm h hBU, fun h => h ▸ Finset.Subset.rfl⟩
        by_cases he : U = B
        · rw [if_pos (heq_iff.mpr he), if_pos he]
        · rw [if_neg (fun h => he (heq_iff.mp h)), if_neg he]
      · have hne : U ≠ B := fun h => hBU (h ▸ Finset.Subset.rfl)
        rw [if_neg hne]
        refine Finset.sum_eq_zero fun C _ => ?_
        have hnot : ¬ (B ∪ C ⊆ U) := fun h => hBU (Finset.Subset.trans Finset.subset_union_left h)
        rw [if_neg hnot, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_boole]
  constructor
  · rintro ⟨H, hHsub, hHcard, hUcard⟩
    refine ⟨univ \ H.biUnion id, hUcard, ?_⟩
    rw [hexact]
    have hmem : H ∈ ((flats n d).powersetCard m).filter fun H' => univ \ H'.biUnion id = univ \ H.biUnion id := by
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨hHsub, hHcard⟩, rfl⟩
    exact_mod_cast Finset.card_pos.mpr ⟨H, hmem⟩
  · rintro ⟨B, hBcard, hpos⟩
    rw [hexact] at hpos
    have hcard_pos : 0 < (((flats n d).powersetCard m).filter fun H => univ \ H.biUnion id = B).card := by
      exact_mod_cast hpos
    obtain ⟨H, hH⟩ := Finset.card_pos.mp hcard_pos
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hH
    exact ⟨H, hH.1.1, hH.1.2, hH.2.symm ▸ hBcard⟩
