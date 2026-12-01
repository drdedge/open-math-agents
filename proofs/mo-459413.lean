import OMAStatements.S_mo_459413
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open OMA.S_mo_459413

private lemma exists_maximal_clique_superset {V : Type*} (G : SimpleGraph V)
    {t : Set V} (ht : G.IsClique t) :
    ∃ m : Set V, Maximal G.IsClique m ∧ t ⊆ m := by
  let S : Set (Set V) := {u : Set V | G.IsClique u ∧ t ⊆ u}
  have hzorn : ∃ m, t ⊆ m ∧ Maximal (fun u => u ∈ S) m := by
    apply zorn_subset_nonempty S _ t ⟨ht, Set.Subset.rfl⟩
    intro c hcS hchain hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · intro x hx y hy hxy
      obtain ⟨sx, hsxc, hxsx⟩ := Set.mem_sUnion.mp hx
      obtain ⟨sy, hsyc, hysy⟩ := Set.mem_sUnion.mp hy
      rcases hchain.total hsxc hsyc with hle | hle
      · exact (hcS hsyc).1 (hle hxsx) hysy hxy
      · exact (hcS hsxc).1 hxsx (hle hysy) hxy
    · obtain ⟨s₀, hs₀⟩ := hne
      exact Set.Subset.trans (hcS hs₀).2 (Set.subset_sUnion_of_mem hs₀)
  obtain ⟨m, htm, hmax⟩ := hzorn
  refine ⟨m, ⟨hmax.prop.1, fun a ha hma => hmax.le_of_ge ⟨ha, Set.Subset.trans htm hma⟩ hma⟩, htm⟩

private lemma isClique_iff_compl_isIndepSet {V : Type*} (G : SimpleGraph V) (s : Set V) :
    G.IsClique s ↔ Gᶜ.IsIndepSet s := by
  constructor
  · intro h x hx y hy hxy hadj
    exact hadj.2 (h hx hy hxy)
  · intro h x hx y hy hxy
    by_contra hnot
    exact h hx hy hxy ⟨hxy, hnot⟩

private lemma uniformMaximalCliques_iff_wellCovered_compl {V : Type*} (G : SimpleGraph V) :
    UniformMaximalCliques G ↔ WellCovered Gᶜ := by
  have hmax_iff : ∀ s : Set V, Maximal G.IsClique s ↔ Maximal Gᶜ.IsIndepSet s := by
    intro s
    simp only [Maximal, isClique_iff_compl_isIndepSet]
  constructor
  · intro hunif s hs t ht
    have hs' : Maximal G.IsClique s := (hmax_iff s).mpr hs
    have ht' : G.IsClique t := (isClique_iff_compl_isIndepSet G t).mpr ht
    obtain ⟨m, hm, htm⟩ := exists_maximal_clique_superset G ht'
    rw [← hunif m s hm hs']
    exact Cardinal.mk_le_mk_of_subset htm
  · intro hwc s t hs ht
    have hs' : Maximal Gᶜ.IsIndepSet s := (hmax_iff s).mp hs
    have ht' : Maximal Gᶜ.IsIndepSet t := (hmax_iff t).mp ht
    exact le_antisymm (hwc t ht' s hs'.prop) (hwc s hs' t ht'.prop)

private lemma cliqueFree3_card_le_two {V : Type*} {G : SimpleGraph V} (hcf : G.CliqueFree 3)
    {s : Set V} (hs : G.IsClique s) :
    s = ∅ ∨ (∃ v, s = {v}) ∨ (∃ u v, G.Adj u v ∧ s = {u, v}) := by
  by_cases h0 : s = ∅
  · exact Or.inl h0
  · obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr h0
    by_cases h1 : ∀ x ∈ s, x = u
    · refine Or.inr (Or.inl ⟨u, ?_⟩)
      ext x; exact ⟨h1 x, fun hx => hx ▸ hu⟩
    · push Not at h1
      obtain ⟨v, hv, hvu⟩ := h1
      have huv : G.Adj u v := hs hu hv hvu.symm
      refine Or.inr (Or.inr ⟨u, v, huv, ?_⟩)
      ext w
      constructor
      · intro hw
        by_contra hnot
        have hwu : w ≠ u := fun h => hnot (Or.inl h)
        have hwv : w ≠ v := fun h => hnot (Or.inr h)
        classical
        let t : Finset V := {u, v, w}
        have hcard : t.card = 3 := by
          simp [t, hvu.symm, hwu.symm, hwv.symm]
        have hcl : G.IsClique (t : Set V) := by
          intro x hx y hy hxy
          simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          apply hs
          · rcases hx with rfl | rfl | rfl <;> assumption
          · rcases hy with rfl | rfl | rfl <;> assumption
          · exact hxy
        exact hcf t ⟨hcl, hcard⟩
      · rintro (rfl | rfl) <;> assumption

private lemma maximal_singleton_iff_isolated {V : Type*} {G : SimpleGraph V} (v : V) :
    Maximal G.IsClique ({v} : Set V) ↔ G.IsIsolated v := by
  constructor
  · intro hmax w hvw
    have hcl : G.IsClique ({v, w} : Set V) := by
      intro x hx y hy hxy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hvw
      · exact hvw.symm
      · exact absurd rfl hxy
    have hsub : ({v} : Set V) ⊆ {v, w} := fun x hx => Or.inl hx
    have hle := hmax.le_of_ge hcl hsub
    have hwv : w = v := hle (Or.inr rfl)
    exact hvw.ne hwv.symm
  · intro hiso
    refine ⟨SimpleGraph.isClique_singleton (a := v), fun a ha hva x hx => ?_⟩
    by_contra hxv
    have hv_mem : v ∈ a := hva rfl
    exact hiso x (ha hv_mem hx (Ne.symm hxv))

private lemma maximal_pair_of_cliqueFree3 {V : Type*} {G : SimpleGraph V} (hcf : G.CliqueFree 3)
    {u v : V} (huv : G.Adj u v) :
    Maximal G.IsClique ({u, v} : Set V) := by
  refine ⟨?_, fun a ha hsub => ?_⟩
  · intro x hx y hy hxy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact huv
    · exact huv.symm
    · exact absurd rfl hxy
  · rcases cliqueFree3_card_le_two hcf ha with rfl | ⟨w, rfl⟩ | ⟨x, y, _, rfl⟩
    · exfalso; exact hsub (Or.inl rfl)
    · have hu : u = w := hsub (Or.inl rfl)
      have hv : v = w := hsub (Or.inr rfl)
      exact absurd (hu.trans hv.symm) huv.ne
    · intro z hz
      have hu : u = x ∨ u = y := hsub (Or.inl rfl)
      have hv : v = x ∨ v = y := hsub (Or.inr rfl)
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv.ne
      · exact hz
      · rcases hz with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
      · exact absurd rfl huv.ne

private def prismGraph : SimpleGraph (Fin 3 × Fin 2) where
  Adj u v := (u.2 = v.2 ∧ u.1 ≠ v.1) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h2, h1⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2.symm, h1.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨_, h1⟩ | ⟨_, h2⟩
    · exact h1 rfl
    · exact h2 rfl⟩

private instance : DecidableRel prismGraph.Adj := fun _ _ => by
  unfold prismGraph; infer_instance

private lemma prismGraph_regular (v : Fin 3 × Fin 2) :
    Nat.card (prismGraph.neighborSet v) = 3 := by
  rw [Nat.card_eq_fintype_card]
  fin_cases v <;> decide

private lemma prismGraph_vertexTransitive : VertexTransitive prismGraph := by
  intro v w
  have hsub3 : ∀ a b : Fin 3, (a + b) - b = a := by decide
  have hadd3 : ∀ a b : Fin 3, (a - b) + b = a := by decide
  have hinv2 : ∀ b : Fin 2, 1 - (1 - b) = b := by decide
  let e : (Fin 3 × Fin 2) ≃ (Fin 3 × Fin 2) :=
    { toFun := fun p => (p.1 + (w.1 - v.1), if v.2 = w.2 then p.2 else 1 - p.2)
      invFun := fun p => (p.1 - (w.1 - v.1), if v.2 = w.2 then p.2 else 1 - p.2)
      left_inv := fun p => by
        apply Prod.ext
        · exact hsub3 p.1 (w.1 - v.1)
        · dsimp only
          split_ifs
          · rfl
          · exact hinv2 p.2
      right_inv := fun p => by
        apply Prod.ext
        · exact hadd3 p.1 (w.1 - v.1)
        · dsimp only
          split_ifs
          · rfl
          · exact hinv2 p.2 }
  refine ⟨⟨e, ?_⟩, ?_⟩
  · intro a b
    dsimp only [prismGraph, e, Equiv.coe_fn_mk]
    have hfin2 : ∀ x y : Fin 2, (1 - x = 1 - y ↔ x = y) := by decide
    have hfin3 : ∀ x y d : Fin 3, (x + d = y + d ↔ x = y) := by decide
    split_ifs <;> simp [hfin2, hfin3]
  · apply Prod.ext
    · change v.1 + (w.1 - v.1) = w.1
      revert v w; decide
    · change (if v.2 = w.2 then v.2 else 1 - v.2) = w.2
      revert v w; decide

private lemma prismGraph_not_uniform : ¬ UniformMaximalCliques prismGraph := by
  intro hunif
  let s : Set (Fin 3 × Fin 2) := {(0, 0), (1, 0), (2, 0)}
  let t : Set (Fin 3 × Fin 2) := {(0, 0), (0, 1)}
  have hs : Maximal prismGraph.IsClique s := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        (try exact absurd rfl hxy) <;> exact Or.inl ⟨rfl, by decide⟩
    · intro a ha hsub x hx
      rcases x with ⟨i, b⟩
      by_cases hb : b = 0
      · subst hb
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · exfalso
        have hne0 : b ≠ 0 := hb
        have h1 : prismGraph.Adj (0, 0) (i, b) :=
          ha (hsub (Or.inl rfl)) hx (fun h => hne0 (congrArg Prod.snd h).symm)
        have h2 : prismGraph.Adj (1, 0) (i, b) :=
          ha (hsub (Or.inr (Or.inl rfl))) hx (fun h => hne0 (congrArg Prod.snd h).symm)
        rcases h1 with ⟨hb0, _⟩ | ⟨hi0, _⟩
        · exact hne0 hb0.symm
        · rcases h2 with ⟨hb0, _⟩ | ⟨hi1, _⟩
          · exact hne0 hb0.symm
          · exact absurd (hi0.trans hi1.symm) (by decide)
  have ht : Maximal prismGraph.IsClique t := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        (try exact absurd rfl hxy) <;> exact Or.inr ⟨rfl, by decide⟩
    · intro a ha hsub x hx
      rcases x with ⟨i, b⟩
      by_cases hi : i = 0
      · subst hi
        fin_cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exfalso
        have h1 : prismGraph.Adj (0, 0) (i, b) :=
          ha (hsub (Or.inl rfl)) hx (fun h => hi (congrArg Prod.fst h).symm)
        have h2 : prismGraph.Adj (0, 1) (i, b) :=
          ha (hsub (Or.inr rfl)) hx (fun h => hi (congrArg Prod.fst h).symm)
        rcases h1 with ⟨hb0, _⟩ | ⟨hi0, _⟩
        · rcases h2 with ⟨hb1, _⟩ | ⟨hi0, _⟩
          · exact absurd (hb0.trans hb1.symm) (by decide)
          · exact hi hi0.symm
        · exact hi hi0.symm
  have heq := hunif s t hs ht
  have hs_card : Cardinal.mk s = 3 := by
    have hfin : s = ↑(({(0, 0), (1, 0), (2, 0)} : Finset (Fin 3 × Fin 2))) := by
      ext x; simp [s]
    have hc := Cardinal.mk_coe_finset (s := ({(0, 0), (1, 0), (2, 0)} : Finset (Fin 3 × Fin 2)))
    rw [hfin]
    simpa using hc
  have ht_card : Cardinal.mk t = 2 := by
    have hfin : t = ↑(({(0, 0), (0, 1)} : Finset (Fin 3 × Fin 2))) := by
      ext x; simp [t]
    have hc := Cardinal.mk_coe_finset (s := ({(0, 0), (0, 1)} : Finset (Fin 3 × Fin 2)))
    rw [hfin]
    simpa using hc
  rw [hs_card, ht_card] at heq
  norm_num at heq

theorem OMA.solution : type_of% @OMA.S_mo_459413.main := by
  refine ⟨fun V G => ⟨uniformMaximalCliques_iff_wellCovered_compl G, fun hcf => ?_⟩,
    ⟨prismGraph, prismGraph_regular, prismGraph_vertexTransitive, prismGraph_not_uniform⟩⟩
  constructor
  · intro hunif
    by_cases hbot : G = ⊥
    · exact Or.inl hbot
    · right
      intro v hiso
      have hex : ∃ x y : V, G.Adj x y := by
        by_contra hall
        push Not at hall
        apply hbot
        ext x y
        simp [hall x y]
      obtain ⟨x, y, hxy⟩ := hex
      have hs : Maximal G.IsClique ({v} : Set V) := (maximal_singleton_iff_isolated v).mpr hiso
      have ht : Maximal G.IsClique ({x, y} : Set V) := maximal_pair_of_cliqueFree3 hcf hxy
      have heq := hunif {v} {x, y} hs ht
      have h1 : Cardinal.mk ({v} : Set V) = 1 := Cardinal.mk_singleton v
      have h2 : Cardinal.mk ({x, y} : Set V) = 2 := by
        classical
        have hfin : ({x, y} : Set V) = ↑(({x, y} : Finset V)) := by ext z; simp
        have hc := Cardinal.mk_coe_finset (s := ({x, y} : Finset V))
        rw [Finset.card_pair hxy.ne, Nat.cast_ofNat] at hc
        rw [hfin]
        exact hc
      rw [h1, h2] at heq
      norm_num at heq
  · rintro hcond s t hs ht
    rcases isEmpty_or_nonempty V with hE | hNE
    · have hst : s = t := by ext x; exact (hE.false x).elim
      rw [hst]
    · obtain ⟨v₀⟩ := hNE
      rcases hcond with rfl | hnoiso
      · have hcard1 : ∀ u : Set V, Maximal (⊥ : SimpleGraph V).IsClique u → Cardinal.mk u = 1 := by
          intro u hu
          rcases cliqueFree3_card_le_two hcf hu.prop with rfl | ⟨v, rfl⟩ | ⟨x, y, hxy, _⟩
          · exfalso
            have hle := hu.le_of_ge (SimpleGraph.isClique_singleton (a := v₀)) (Set.empty_subset {v₀})
            exact hle (Set.mem_singleton v₀)
          · exact Cardinal.mk_singleton v
          · exact False.elim hxy
        exact (hcard1 s hs).trans (hcard1 t ht).symm
      · have hcard2 : ∀ u : Set V, Maximal G.IsClique u → Cardinal.mk u = 2 := by
          intro u hu
          rcases cliqueFree3_card_le_two hcf hu.prop with rfl | ⟨v, rfl⟩ | ⟨x, y, hxy, rfl⟩
          · exfalso
            have hle := hu.le_of_ge (SimpleGraph.isClique_singleton (a := v₀)) (Set.empty_subset {v₀})
            exact hle (Set.mem_singleton v₀)
          · exact absurd ((maximal_singleton_iff_isolated v).mp hu) (hnoiso v)
          · classical
            have hfin : ({x, y} : Set V) = ↑(({x, y} : Finset V)) := by ext z; simp
            have hc := Cardinal.mk_coe_finset (s := ({x, y} : Finset V))
            rw [Finset.card_pair hxy.ne, Nat.cast_ofNat] at hc
            rw [hfin]
            exact hc
        exact (hcard2 s hs).trans (hcard2 t ht).symm
