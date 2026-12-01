import OMAStatements.S_mo_432533

open OMA.S_mo_432533 Set Set.powersetCard

private lemma sub_add_one_lt_choose (n d : ℕ) (hd : 2 ≤ d) (hdn : d < n) :
    n - d + 1 < n.choose d := by
  induction n generalizing d with
  | zero => omega
  | succ m ih =>
      by_cases hdm : d = m
      · subst hdm
        have hch : (d + 1).choose d = d + 1 := Nat.choose_succ_self_right d
        omega
      · have hlt : d < m := by omega
        have hm := ih d hd hlt
        rcases d with _ | d'
        · omega
        · have hch : (m + 1).choose (d' + 1) = m.choose d' + m.choose (d' + 1) :=
            Nat.choose_succ_succ m d'
          have hpos : 1 ≤ m.choose d' := Nat.choose_pos (by omega)
          omega

theorem OMA.solution : type_of% @OMA.S_mo_432533.main := by
  intro F _ n d hd hdn
  refine ⟨?_, ?_, sub_add_one_lt_choose n d hd hdn⟩
  · let b : Module.Basis (Fin n) F (Fin n → F) := Pi.basisFun F (Fin n)
    have hcard : Fintype.card (Finset.powersetCard d (Finset.univ : Finset (Fin n))) = n.choose d := by
      simp [Finset.card_powersetCard, Fintype.card_fin]
    have hcard_p : Fintype.card (powersetCard (Fin n) d) = n.choose d := by
      have heq : powersetCard (Fin n) d ≃ {s : Finset (Fin n) // s ∈ Finset.powersetCard d Finset.univ} :=
        { toFun := fun s => ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
          invFun := fun s => ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]
    let e : Fin (n.choose d) ≃ powersetCard (Fin n) d :=
      (Fintype.equivFinOfCardEq hcard_p).symm
    let emb : Fin (n.choose d) → Fin d ↪o Fin n :=
      fun i => powersetCard.ofFinEmbEquiv.symm (e i)
    let v : Fin (n.choose d) → Fin d → (Fin n → F) :=
      fun i k => b (emb i k)
    have hv_li : ∀ i, LinearIndependent F (v i) := fun i =>
      b.linearIndependent.comp (emb i) (emb i).injective
    have hv_rank : ∀ i, Module.finrank F (Submodule.span F (Set.range (v i))) = d := by
      intro i
      rw [finrank_span_eq_card (hv_li i), Fintype.card_fin]
    let U : Fin (n.choose d) → Gr F n d :=
      fun i => ⟨Submodule.span F (Set.range (v i)), hv_rank i⟩
    refine ⟨U, ?_, ?_⟩
    · intro i j hij
      have hspan : Submodule.span F (Set.range (v i)) = Submodule.span F (Set.range (v j)) :=
        congrArg Subtype.val hij
      have hset : (e i).val = (e j).val := by
        have hsub : ∀ p q : Fin (n.choose d),
            Submodule.span F (Set.range (v p)) ≤ Submodule.span F (Set.range (v q)) →
            (e p).val ⊆ (e q).val := by
          intro p q hle x hx
          obtain ⟨k, hk⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem (e p) x).mpr hx
          have hmem : b x ∈ Submodule.span F (Set.range (v q)) := by
            apply hle
            exact Submodule.subset_span ⟨k, by simp [v, emb, hk]⟩
          rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
          obtain ⟨c, hc⟩ := hmem
          have hx_coord := congrFun hc x
          simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, b,
            Pi.basisFun_apply, Pi.single_apply, ite_true] at hx_coord
          by_contra hnot
          have hzero : ∀ l : Fin d, (if x = emb q l then (1 : F) else 0) = 0 := by
            intro l
            have hne : x ≠ emb q l := by
              intro hEq
              apply hnot
              have hmem_range : x ∈ Set.range (powersetCard.ofFinEmbEquiv.symm (e q)) := ⟨l, hEq.symm⟩
              exact (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem (e q) x).mp hmem_range
            simp [hne]
          have : ∑ l ∈ c.support, c l * (if x = emb q l then (1 : F) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro l _
            rw [hzero l, mul_zero]
          have : (0 : F) = 1 := this.symm.trans hx_coord
          exact zero_ne_one this
        exact Finset.Subset.antisymm (hsub i j hspan.le) (hsub j i hspan.ge)
      exact e.injective (Subtype.ext hset)
    · refine ⟨v, fun i => ⟨hv_li i, rfl⟩, ?_⟩
      have hli := exteriorPower.ιMulti_family_linearIndependent_ofBasis F d b
      have hcomp := hli.comp e e.injective
      simpa only [Function.comp_def, v, emb, exteriorPower.ιMulti_family] using hcomp
  · intro N U hDil
    by_cases hN : N = 0
    · omega
    · have hne : (Finset.univ : Finset (Fin N)).Nonempty := by
        haveI : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
        exact Finset.univ_nonempty
      have h1 := hDil Finset.univ hne
      rw [Finset.card_univ, Fintype.card_fin] at h1
      have h2 : Module.finrank F (⨆ i ∈ (Finset.univ : Finset (Fin N)), (U i).val :
          Submodule F (Fin n → F)) ≤ Module.finrank F (Fin n → F) :=
        Submodule.finrank_le _
      simp [Module.finrank_pi_fintype] at h2
      omega
