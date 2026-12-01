import OMAStatements.S_mo_155630

open OMA.S_mo_155630 SimpleGraph Finset

private lemma fin_neg_one_val (n : ℕ) : (-1 : Fin (n + 3)).val = n + 2 := by
  rw [Fin.val_neg, Fin.val_one']
  simp [Nat.mod_eq_of_lt (show 1 < n + 3 by omega)]

private lemma fin_one_ne_zero (n : ℕ) : (1 : Fin (n + 3)) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma fin_ofNat_succ (n k : ℕ) :
    Fin.ofNat (n + 3) (k + 1) = Fin.ofNat (n + 3) k + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, Fin.val_one',
    Nat.mod_eq_of_lt (show 1 < n + 3 by omega), Nat.mod_add_mod]

private lemma cycleGraph_adj_succ {n : ℕ} (x : Fin (n + 3)) :
    (cycleGraph (n + 3)).Adj x (x + 1) := by
  rw [cycleGraph_adj]
  right
  abel

private lemma cycleGraph_twoConn (n : ℕ) : TwoConn (cycleGraph (n + 3)) := by
  refine ⟨cycleGraph_connected, fun v => ?_⟩
  have hv1 : v + 1 ∈ ({v}ᶜ : Set (Fin (n + 3))) := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    apply fin_one_ne_zero n
    have := congrArg (fun z => z - v) h
    simpa [add_sub_cancel_left] using this
  haveI : Nonempty ({v}ᶜ : Set (Fin (n + 3))) := ⟨⟨v + 1, hv1⟩⟩
  refine ⟨fun a b => ?_⟩
  have hreach : ∀ k : ℕ, (hk : k < n + 2) →
      ∃ hkmem : v + 1 + Fin.ofNat (n + 3) k ∈ ({v}ᶜ : Set (Fin (n + 3))),
        ((cycleGraph (n + 3)).induce ({v}ᶜ : Set (Fin (n + 3)))).Reachable
          ⟨v + 1, hv1⟩ ⟨v + 1 + Fin.ofNat (n + 3) k, hkmem⟩ := by
    intro k
    induction k with
    | zero =>
        intro _
        have h0 : v + 1 + Fin.ofNat (n + 3) 0 = v + 1 := by
          apply Fin.ext; simp
        refine ⟨h0.symm ▸ hv1, ?_⟩
        have heq : (⟨v + 1 + Fin.ofNat (n + 3) 0, h0.symm ▸ hv1⟩ :
            ({v}ᶜ : Set (Fin (n + 3)))) = ⟨v + 1, hv1⟩ := Subtype.ext h0
        rw [heq]
    | succ k ih =>
        intro hk
        obtain ⟨hprev_mem, hprev_reach⟩ := ih (by omega)
        have hcur_mem : v + 1 + Fin.ofNat (n + 3) (k + 1) ∈ ({v}ᶜ : Set (Fin (n + 3))) := by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          intro h
          have hstep1 : (1 : Fin (n + 3)) + Fin.ofNat (n + 3) (k + 1) = Fin.ofNat (n + 3) (k + 2) := by
            rw [fin_ofNat_succ n (k + 1)]; abel
          have h0 : Fin.ofNat (n + 3) (k + 2) = 0 := by
            rw [← hstep1]
            have hsub := congrArg (fun z => z - v) h
            have h1 : v + 1 + Fin.ofNat (n + 3) (k + 1) - v =
                1 + Fin.ofNat (n + 3) (k + 1) := by abel
            have h2 : v - v = 0 := sub_self v
            rw [h1, h2] at hsub
            exact hsub
          have hval := congrArg Fin.val h0
          rw [Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
          omega
        refine ⟨hcur_mem, hprev_reach.trans ?_⟩
        apply SimpleGraph.Adj.reachable
        show (cycleGraph (n + 3)).Adj (v + 1 + Fin.ofNat (n + 3) k)
          (v + 1 + Fin.ofNat (n + 3) (k + 1))
        rw [fin_ofNat_succ, ← add_assoc]
        exact cycleGraph_adj_succ _
  have hto : ∀ z : ({v}ᶜ : Set (Fin (n + 3))),
      ((cycleGraph (n + 3)).induce ({v}ᶜ : Set (Fin (n + 3)))).Reachable ⟨v + 1, hv1⟩ z := by
    intro z
    have hz_ne : z.1 ≠ v := z.2
    have hlt : (z.1 - (v + 1)).val < n + 2 := by
      have hlt3 : (z.1 - (v + 1)).val < n + 3 := (z.1 - (v + 1)).isLt
      have hne2 : (z.1 - (v + 1)).val ≠ n + 2 := by
        intro heq
        have hfin : z.1 - (v + 1) = (-1 : Fin (n + 3)) := Fin.ext (heq.trans (fin_neg_one_val n).symm)
        apply hz_ne
        calc z.1 = (z.1 - (v + 1)) + (v + 1) := by abel
          _ = (-1) + (v + 1) := by rw [hfin]
          _ = v := by abel
      omega
    obtain ⟨hmem, hr⟩ := hreach (z.1 - (v + 1)).val hlt
    have hofNat : Fin.ofNat (n + 3) (z.1 - (v + 1)).val = z.1 - (v + 1) := by
      apply Fin.ext
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (z.1 - (v + 1)).isLt]
    have heq : (⟨v + 1 + Fin.ofNat (n + 3) (z.1 - (v + 1)).val, hmem⟩ :
        ({v}ᶜ : Set (Fin (n + 3)))) = z := by
      apply Subtype.ext
      dsimp only
      rw [hofNat]
      abel
    rwa [heq] at hr
  exact (hto a).symm.trans (hto b)

private lemma cycleGraph_edgeFinset_card (n : ℕ) :
    (cycleGraph (n + 3)).edgeFinset.card = n + 3 := by
  have h := (cycleGraph (n + 3)).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin (n + 3), (cycleGraph (n + 3)).degree v = 2 :=
    fun _ => cycleGraph_degree_three_le
  simp_rw [hdeg] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

private lemma cycleGraph_edge_form {n : ℕ} {e : Sym2 (Fin (n + 3))}
    (he : e ∈ (cycleGraph (n + 3)).edgeFinset) :
    ∃ x : Fin (n + 3), e = s(x, x + 1) := by
  rw [SimpleGraph.mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ u v =>
      rw [SimpleGraph.mem_edgeSet, cycleGraph_adj] at he
      rcases he with h | h
      · refine ⟨v, ?_⟩
        have hu : u = v + 1 := by rw [← h]; abel
        rw [hu, Sym2.eq_swap]
      · refine ⟨u, ?_⟩
        have hv : v = u + 1 := by rw [← h]; abel
        rw [hv]

private lemma cycleGraph_edge_pair_eq {n : ℕ} {x y : Fin (n + 3)}
    (h : s(x, x + 1) = s(y, y + 1)) : x = y := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · exfalso
    have h20 : (1 : Fin (n + 3)) + 1 = 0 := by
      have : (x + 1) + 1 = x := by rw [h2, h1]
      have hsub := congrArg (fun z => z - x) this
      have hl : (x + 1) + 1 - x = 1 + 1 := by abel
      rw [hl, sub_self] at hsub
      exact hsub
    have hv := congrArg Fin.val h20
    rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (show 1 < n + 3 by omega),
      Nat.mod_eq_of_lt (show 1 + 1 < n + 3 by omega)] at hv
    omega

private lemma cycleGraph_remove_one_reachable {n : ℕ} (x : Fin (n + 3)) :
    (fromEdgeSet (((cycleGraph (n + 3)).edgeFinset.erase s(x, x + 1) :
      Finset (Sym2 (Fin (n + 3)))) : Set (Sym2 (Fin (n + 3))))).Reachable (x + 1) x := by
  set S := (cycleGraph (n + 3)).edgeFinset.erase s(x, x + 1)
  have hstep : ∀ k : ℕ, k ≤ n + 2 →
      (fromEdgeSet (S : Set (Sym2 (Fin (n + 3))))).Reachable
        (x + 1) (x + 1 + Fin.ofNat (n + 3) k) := by
    intro k
    induction k with
    | zero =>
        intro _
        have h0 : x + 1 + Fin.ofNat (n + 3) 0 = x + 1 := by apply Fin.ext; simp
        rw [h0]
    | succ k ih =>
        intro hk
        refine (ih (by omega)).trans ?_
        apply SimpleGraph.Adj.reachable
        rw [SimpleGraph.fromEdgeSet_adj]
        have h1 : x + 1 + Fin.ofNat (n + 3) (k + 1) = (x + 1 + Fin.ofNat (n + 3) k) + 1 := by
          rw [fin_ofNat_succ, ← add_assoc]
        refine ⟨?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_erase]
          refine ⟨?_, ?_⟩
          · intro heq
            rw [h1] at heq
            have hxy := cycleGraph_edge_pair_eq heq
            have hstep1 : (1 : Fin (n + 3)) + Fin.ofNat (n + 3) k = Fin.ofNat (n + 3) (k + 1) := by
              rw [fin_ofNat_succ n k]; abel
            have h0 : Fin.ofNat (n + 3) (k + 1) = 0 := by
              rw [← hstep1]
              have hsub := congrArg (fun z => z - x) hxy
              have hl : x + 1 + Fin.ofNat (n + 3) k - x = 1 + Fin.ofNat (n + 3) k := by abel
              rw [hl, sub_self] at hsub
              exact hsub
            have hv := congrArg Fin.val h0
            rw [Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
            omega
          · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, h1]
            exact cycleGraph_adj_succ _
        · intro heq
          rw [h1] at heq
          apply fin_one_ne_zero n
          have hsub := congrArg (fun z => z - (x + 1 + Fin.ofNat (n + 3) k)) heq
          have hr : (x + 1 + Fin.ofNat (n + 3) k) + 1 - (x + 1 + Fin.ofNat (n + 3) k) = 1 := by abel
          rw [sub_self, hr] at hsub
          exact hsub.symm
  have hfin := hstep (n + 2) le_rfl
  have hend : x + 1 + Fin.ofNat (n + 3) (n + 2) = x := by
    have h0 : (1 : Fin (n + 3)) + Fin.ofNat (n + 3) (n + 2) = 0 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one', Fin.val_ofNat, Fin.val_zero,
        Nat.mod_eq_of_lt (show 1 < n + 3 by omega),
        Nat.mod_eq_of_lt (show n + 2 < n + 3 by omega)]
      have : 1 + (n + 2) = n + 3 := by omega
      rw [this, Nat.mod_self]
    calc x + 1 + Fin.ofNat (n + 3) (n + 2)
        = x + (1 + Fin.ofNat (n + 3) (n + 2)) := by abel
      _ = x + 0 := by rw [h0]
      _ = x := add_zero x
  rwa [hend] at hfin

private lemma cycleGraph_cut_forces_all {n : ℕ}
    (S : Finset (Sym2 (Fin (n + 3)))) (hS : S ⊆ (cycleGraph (n + 3)).edgeFinset)
    {u v : Fin (n + 3)} (huv : s(u, v) ∈ (cycleGraph (n + 3)).edgeFinset)
    (hnot : s(u, v) ∉ S)
    (hreach : (fromEdgeSet (S : Set (Sym2 (Fin (n + 3))))).Reachable u v) :
    S = (cycleGraph (n + 3)).edgeFinset.erase s(u, v) := by
  obtain ⟨x, hxe⟩ := cycleGraph_edge_form huv
  apply Finset.Subset.antisymm
  · exact Finset.subset_erase.mpr ⟨hS, hnot⟩
  · intro e he
    rw [Finset.mem_erase] at he
    obtain ⟨hne, heG⟩ := he
    by_contra heS
    obtain ⟨y, rfl⟩ := cycleGraph_edge_form heG
    have hyx : y ≠ x := by
      intro h; subst h; exact hne hxe.symm
    let k : ℕ := (y - (x + 1)).val
    have hk_lt : k < n + 2 := by
      have hlt3 : k < n + 3 := (y - (x + 1)).isLt
      have hne2 : k ≠ n + 2 := by
        intro heq
        have hfin : y - (x + 1) = (-1 : Fin (n + 3)) :=
          Fin.ext (heq.trans (fin_neg_one_val n).symm)
        apply hyx
        calc y = (y - (x + 1)) + (x + 1) := by abel
          _ = (-1) + (x + 1) := by rw [hfin]
          _ = x := by abel
      omega
    let C : Set (Fin (n + 3)) := {z | (z - (x + 1)).val ≤ k}
    have hC_step : ∀ a b : Fin (n + 3),
        (fromEdgeSet (S : Set (Sym2 (Fin (n + 3))))).Adj a b → (a ∈ C ↔ b ∈ C) := by
      intro a b hab
      rw [SimpleGraph.fromEdgeSet_adj] at hab
      have habS : s(a, b) ∈ S := hab.1
      have habG : s(a, b) ∈ (cycleGraph (n + 3)).edgeFinset := hS habS
      have hne_x : s(a, b) ≠ s(x, x + 1) := fun h => hnot (hxe ▸ h ▸ habS)
      have hne_y : s(a, b) ≠ s(y, y + 1) := fun h => heS (h ▸ habS)
      have hedge_step : ∀ w : Fin (n + 3), w ≠ x → w ≠ y → (w ∈ C ↔ w + 1 ∈ C) := by
        intro w hwx hwy
        show (w - (x + 1)).val ≤ k ↔ ((w + 1) - (x + 1)).val ≤ k
        have hwd_ne2 : (w - (x + 1)).val ≠ n + 2 := by
          intro heq
          have hfin : w - (x + 1) = (-1 : Fin (n + 3)) :=
            Fin.ext (heq.trans (fin_neg_one_val n).symm)
          apply hwx
          calc w = (w - (x + 1)) + (x + 1) := by abel
            _ = (-1) + (x + 1) := by rw [hfin]
            _ = x := by abel
        have hwd_lt : (w - (x + 1)).val < n + 2 := by
          have := (w - (x + 1)).isLt; omega
        have hwd_nek : (w - (x + 1)).val ≠ k := by
          intro heq
          apply hwy
          have hfin : w - (x + 1) = y - (x + 1) := Fin.ext heq
          calc w = (w - (x + 1)) + (x + 1) := by abel
            _ = (y - (x + 1)) + (x + 1) := by rw [hfin]
            _ = y := by abel
        have hsucc_val : ((w + 1) - (x + 1)).val = (w - (x + 1)).val + 1 := by
          have hrew : (w + 1) - (x + 1) = (w - (x + 1)) + 1 := by abel
          rw [hrew, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n + 3 by omega),
            Nat.mod_eq_of_lt (by omega)]
        rw [hsucc_val]
        omega
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, cycleGraph_adj] at habG
      rcases habG with h | h
      · have ha : a = b + 1 := by rw [← h]; abel
        subst ha
        have hbx : b ≠ x := fun h => hne_x (by rw [h, Sym2.eq_swap])
        have hby : b ≠ y := fun h => hne_y (by rw [h, Sym2.eq_swap])
        exact (hedge_step b hbx hby).symm
      · have hb : b = a + 1 := by rw [← h]; abel
        subst hb
        have hax : a ≠ x := fun h => hne_x (by rw [h])
        have hay : a ≠ y := fun h => hne_y (by rw [h])
        exact hedge_step a hax hay
    have hwalk_C : ∀ {a b : Fin (n + 3)},
        (fromEdgeSet (S : Set (Sym2 (Fin (n + 3))))).Walk a b → (a ∈ C ↔ b ∈ C) := by
      intro a b p
      induction p with
      | nil => exact Iff.rfl
      | cons h _ ih => exact (hC_step _ _ h).trans ih
    obtain ⟨p⟩ := hreach
    have huv_iff : u ∈ C ↔ v ∈ C := hwalk_C p
    have hx1_in : x + 1 ∈ C := by
      show ((x + 1) - (x + 1)).val ≤ k
      simp
    have hx_not : x ∉ C := by
      show ¬ (x - (x + 1)).val ≤ k
      have : (x - (x + 1)).val = n + 2 := by
        have hrew : x - (x + 1) = (-1 : Fin (n + 3)) := by abel
        rw [hrew, fin_neg_one_val]
      omega
    rw [Sym2.eq_iff] at hxe
    rcases hxe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hx_not (huv_iff.mpr hx1_in)
    · exact hx_not (huv_iff.mp hx1_in)

private lemma cycleGraph_prob (n : ℕ) (B : Finset (Sym2 (Fin (n + 3))))
    (hB : B ⊆ (cycleGraph (n + 3)).edgeFinset) :
    probability (cycleGraph (n + 3)).edgeFinset B =
      if B.card = 1 then 1 / (2 : ℝ) ^ (n + 3) else 0 := by
  unfold probability
  rw [cycleGraph_edgeFinset_card]
  split_ifs with hcard
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard
    have heG : e ∈ (cycleGraph (n + 3)).edgeFinset := hB (Finset.mem_singleton_self e)
    obtain ⟨x, rfl⟩ := cycleGraph_edge_form heG
    have hgood_eq : good (cycleGraph (n + 3)).edgeFinset {s(x, x + 1)} =
        {(cycleGraph (n + 3)).edgeFinset.erase s(x, x + 1)} := by
      ext S
      classical
      simp only [good, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · rintro ⟨hSG, hdisj, u, v, huvB, hreach⟩
        have huv_eq : s(u, v) = s(x, x + 1) := huvB
        have hnot : s(u, v) ∉ S := by
          rw [huv_eq]
          exact Finset.disjoint_singleton_left.mp hdisj
        have hS := cycleGraph_cut_forces_all S hSG (huv_eq ▸ heG) hnot hreach
        rwa [huv_eq] at hS
      · rintro rfl
        refine ⟨Finset.erase_subset _ _, ?_, x + 1, x, ?_, cycleGraph_remove_one_reachable x⟩
        · rw [Finset.disjoint_singleton_left]
          exact Finset.notMem_erase _ _
        · rw [Sym2.eq_swap]
    rw [hgood_eq, Finset.card_singleton, Nat.cast_one]
  · have hgood_empty : good (cycleGraph (n + 3)).edgeFinset B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS
      classical
      simp only [good, Finset.mem_filter, Finset.mem_powerset] at hS
      obtain ⟨hSG, hdisj, u, v, huvB, hreach⟩ := hS
      have hnot : s(u, v) ∉ S := Finset.disjoint_left.mp hdisj huvB
      have hSeq := cycleGraph_cut_forces_all S hSG (hB huvB) hnot hreach
      have hB_ne_empty : B.Nonempty := ⟨s(u, v), huvB⟩
      have hpos : 0 < B.card := hB_ne_empty.card_pos
      obtain ⟨e', he'B, he'ne⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) s(u, v)
      have he'S : e' ∈ S := by
        rw [hSeq, Finset.mem_erase]
        exact ⟨he'ne, hB he'B⟩
      exact Finset.disjoint_left.mp hdisj he'B he'S
    rw [hgood_empty, Finset.card_empty, Nat.cast_zero, zero_div]

private lemma structural_lower_bound (V : Type) (E B W : Finset (Sym2 V))
    (hBE : B ⊆ E) (hWE : W ⊆ E) (hBW : Disjoint B W)
    (hreach : ∃ u v : V, s(u, v) ∈ B ∧ (fromEdgeSet (W : Set (Sym2 V))).Reachable u v) :
    1 / (2 : ℝ) ^ (B.card + W.card) ≤ probability E B := by
  classical
  let R : Finset (Sym2 V) := E \ (B ∪ W)
  let f : Finset (Sym2 V) → Finset (Sym2 V) := fun T => W ∪ T
  have hf_inj : Set.InjOn f (R.powerset : Set (Finset (Sym2 V))) := by
    intro T₁ hT₁ T₂ hT₂ heq
    change W ∪ T₁ = W ∪ T₂ at heq
    simp only [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
    have hdisj1 : Disjoint W T₁ := by
      refine Finset.disjoint_left.mpr fun e heW heT => ?_
      have := Finset.mem_sdiff.mp (hT₁ heT)
      exact this.2 (Finset.mem_union_right B heW)
    have hdisj2 : Disjoint W T₂ := by
      refine Finset.disjoint_left.mpr fun e heW heT => ?_
      have := Finset.mem_sdiff.mp (hT₂ heT)
      exact this.2 (Finset.mem_union_right B heW)
    calc T₁ = (W ∪ T₁) \ W := (Finset.union_sdiff_cancel_left hdisj1).symm
      _ = (W ∪ T₂) \ W := by rw [heq]
      _ = T₂ := Finset.union_sdiff_cancel_left hdisj2
  have hf_maps : Set.MapsTo f (R.powerset : Set (Finset (Sym2 V)))
      (good E B : Set (Finset (Sym2 V))) := by
    intro T hT
    simp only [Finset.mem_coe, Finset.mem_powerset] at hT
    simp only [Finset.mem_coe, good, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.union_subset hWE (hT.trans Finset.sdiff_subset)
    · refine Finset.disjoint_union_right.mpr ⟨hBW, ?_⟩
      refine Finset.disjoint_left.mpr fun e heB heT => ?_
      have := Finset.mem_sdiff.mp (hT heT)
      exact this.2 (Finset.mem_union_left W heB)
    · obtain ⟨u, v, huvB, hr⟩ := hreach
      refine ⟨u, v, huvB, hr.mono (SimpleGraph.fromEdgeSet_mono ?_)⟩
      exact Finset.coe_subset.mpr Finset.subset_union_left
  have hcard_le : (R.powerset).card ≤ (good E B).card :=
    Finset.card_le_card_of_injOn f hf_maps hf_inj
  rw [Finset.card_powerset] at hcard_le
  have hBW_sub : B ∪ W ⊆ E := Finset.union_subset hBE hWE
  have hR_card : R.card + (B.card + W.card) = E.card := by
    have h1 : R.card + (B ∪ W).card = E.card := Finset.card_sdiff_add_card_eq_card hBW_sub
    have h2 : (B ∪ W).card = B.card + W.card := Finset.card_union_of_disjoint hBW
    omega
  unfold probability
  have hposE : (0 : ℝ) < (2 : ℝ) ^ E.card := by positivity
  have hposBW : (0 : ℝ) < (2 : ℝ) ^ (B.card + W.card) := by positivity
  have hcast : ((2 : ℝ) ^ R.card) ≤ ((good E B).card : ℝ) := by
    exact_mod_cast hcard_le
  have hpow : (2 : ℝ) ^ E.card = (2 : ℝ) ^ R.card * (2 : ℝ) ^ (B.card + W.card) := by
    rw [← pow_add, hR_card]
  calc 1 / (2 : ℝ) ^ (B.card + W.card)
      = (2 : ℝ) ^ R.card / (2 : ℝ) ^ E.card := by
          rw [hpow, div_eq_div_iff hposBW.ne' (mul_pos (by positivity) hposBW).ne']
          ring
    _ ≤ ((good E B).card : ℝ) / (2 : ℝ) ^ E.card := by
          exact div_le_div_of_nonneg_right hcast hposE.le

theorem OMA.solution : type_of% @OMA.S_mo_155630.main :=
  ⟨fun n => ⟨cycleGraph_twoConn n, cycleGraph_prob n⟩, structural_lower_bound⟩
