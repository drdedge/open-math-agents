import OMAStatements.S_mo_356603

private structure CoCountReal where
  val : ℝ

private instance : TopologicalSpace CoCountReal where
  IsOpen U := U = ∅ ∨ Uᶜ.Countable
  isOpen_univ := Or.inr (by simp)
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs
    · left; simp
    · rcases ht with rfl | ht
      · left; simp
      · right
        rw [Set.compl_inter]
        exact hs.union ht
  isOpen_sUnion S hS := by
    by_cases hne : ∃ t ∈ S, t ≠ ∅
    · rcases hne with ⟨t, htS, htne⟩
      have htc : tᶜ.Countable := (hS t htS).resolve_left htne
      right
      exact htc.mono (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem htS))
    · left
      ext x
      simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro t htS hxt
      exact hne ⟨t, htS, Set.nonempty_iff_ne_empty.mp ⟨x, hxt⟩⟩

private lemma coCountReal_isClosed_of_countable {F : Set CoCountReal} (hF : F.Countable) :
    IsClosed F := by
  rw [← isOpen_compl_iff]
  right
  simpa using hF

private lemma coCountReal_not_countable_univ : ¬ (Set.univ : Set CoCountReal).Countable := by
  intro h
  have himg : (CoCountReal.val '' (Set.univ : Set CoCountReal)).Countable := h.image CoCountReal.val
  have huniv : CoCountReal.val '' (Set.univ : Set CoCountReal) = Set.univ := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨⟨x⟩, rfl⟩
  rw [huniv] at himg
  exact Cardinal.not_countable_real himg

private instance : PreconnectedSpace CoCountReal := by
  refine ⟨?_⟩
  intro U V hU hV _ hUne hVne
  have hUc : Uᶜ.Countable := hU.resolve_left (Set.nonempty_iff_ne_empty.mp (by simpa using hUne))
  have hVc : Vᶜ.Countable := hV.resolve_left (Set.nonempty_iff_ne_empty.mp (by simpa using hVne))
  by_contra hempty
  have hsub : (Set.univ : Set CoCountReal) ⊆ Uᶜ ∪ Vᶜ := by
    intro x _
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
    exact hempty ⟨x, Set.mem_univ x, hnot.1, hnot.2⟩
  exact coCountReal_not_countable_univ ((hUc.union hVc).mono hsub)

private instance : ConnectedSpace CoCountReal := ⟨⟨⟨0⟩⟩⟩

private lemma continuous_unitInterval_coCountReal_const (γ : C(unitInterval, CoCountReal)) :
    ∀ s t : unitInterval, γ s = γ t := by
  by_contra hnot
  push Not at hnot
  obtain ⟨s₀, t₀, hne⟩ := hnot
  by_cases hfin : (Set.range γ).Finite
  · let A : Set unitInterval := γ ⁻¹' {γ s₀}
    let B : Set unitInterval := γ ⁻¹' (Set.range γ \ {γ s₀})
    have hA_closed : IsClosed A :=
      (coCountReal_isClosed_of_countable (Set.countable_singleton _)).preimage γ.continuous
    have hB_closed : IsClosed B :=
      (coCountReal_isClosed_of_countable (hfin.sdiff.countable)).preimage γ.continuous
    have hunion : (Set.univ : Set unitInterval) ⊆ A ∪ B := by
      intro x _
      by_cases hx : γ x = γ s₀
      · exact Or.inl hx
      · exact Or.inr ⟨⟨x, rfl⟩, hx⟩
    have hdisj : (Set.univ : Set unitInterval) ∩ (A ∩ B) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hxA, hxB⟩
      exact hxB.2 hxA
    have hcases := isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_univ
      A B hA_closed hB_closed hunion hdisj
    rcases hcases with hA | hB
    · exact hne.symm (hA (Set.mem_univ t₀))
    · exact (hB (Set.mem_univ s₀)).2 rfl
  · have hinf : (Set.range γ).Infinite := hfin
    have : Infinite (Set.range γ) := Set.infinite_coe_iff.mpr hinf
    let emb : ℕ ↪ Set.range γ := Infinite.natEmbedding (Set.range γ)
    have hex : ∀ n : ℕ, ∃ t : unitInterval, γ t = (emb n).1 := fun n => (emb n).2
    choose seq hseq using hex
    obtain ⟨tStar, _, φ, hφ_mono, hφ_tend⟩ :=
      isCompact_univ.tendsto_subseq (fun n => Set.mem_univ (seq n))
    have hφ_inj : Function.Injective (fun k => γ (seq (φ k))) := by
      intro i j hij
      dsimp only at hij
      rw [hseq, hseq] at hij
      exact hφ_mono.injective (emb.injective (Subtype.ext hij))
    have hex_shift : ∃ N : ℕ, ∀ k ≥ N, γ (seq (φ k)) ≠ γ tStar := by
      by_cases hhit : ∃ k₀ : ℕ, γ (seq (φ k₀)) = γ tStar
      · obtain ⟨k₀, hk₀⟩ := hhit
        refine ⟨k₀ + 1, fun k hk heq => ?_⟩
        have := hφ_inj (heq.trans hk₀.symm)
        omega
      · exact ⟨0, fun k _ heq => hhit ⟨k, heq⟩⟩
    obtain ⟨N, hN⟩ := hex_shift
    let F : Set CoCountReal := Set.range (fun k : ℕ => γ (seq (φ (k + N))))
    have hF_closed : IsClosed F :=
      coCountReal_isClosed_of_countable (Set.countable_range _)
    have hpre_closed : IsClosed (γ ⁻¹' F) := hF_closed.preimage γ.continuous
    have htend_shift : Filter.Tendsto (fun k : ℕ => seq (φ (k + N))) Filter.atTop (nhds tStar) :=
      hφ_tend.comp (Filter.tendsto_add_atTop_nat N)
    have hmem_star : tStar ∈ γ ⁻¹' F :=
      hpre_closed.mem_of_tendsto htend_shift (Filter.Eventually.of_forall fun k => ⟨k, rfl⟩)
    obtain ⟨k, hk⟩ := hmem_star
    exact hN (k + N) (by omega) hk

theorem OMA.solution : type_of% @OMA.S_mo_356603.main := by
  intro hAll
  let X : TopCat := TopCat.of PUnit
  let Y : TopCat := TopCat.of (ULift CoCountReal)
  let i : ContinuousMap X Y := ⟨fun _ => ULift.up ⟨0⟩, continuous_const⟩
  have hmono : ∀ (Z : TopCat) (f g : ContinuousMap Z X),
      ContinuousMap.Homotopic (i.comp f) (i.comp g) → ContinuousMap.Homotopic f g := by
    intro Z f g _
    have hfg : f = g := by
      ext z
    subst hfg
    exact ContinuousMap.Homotopic.refl f
  obtain ⟨W, e, r, hre, _, hei⟩ := hAll X Y i hmono
  haveI hY_conn : ConnectedSpace Y :=
    Homeomorph.ulift.symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous
  have he_i : e (i PUnit.unit) = Sum.inl PUnit.unit := by
    obtain ⟨H⟩ := hei
    let path : C(unitInterval, X ⊕ W) :=
      ⟨fun t => H (t, PUnit.unit), H.continuous.comp (Continuous.prodMk_left PUnit.unit)⟩
    have hpre_clopen : IsClopen (path ⁻¹' Set.range (Sum.inl : X → X ⊕ W)) :=
      ⟨isClosed_range_inl.preimage path.continuous, isOpen_range_inl.preimage path.continuous⟩
    have h1 : (1 : unitInterval) ∈ path ⁻¹' Set.range (Sum.inl : X → X ⊕ W) := by
      change H (1, PUnit.unit) ∈ Set.range Sum.inl
      rw [H.apply_one]
      exact ⟨PUnit.unit, rfl⟩
    have huniv : path ⁻¹' Set.range (Sum.inl : X → X ⊕ W) = Set.univ :=
      isClopen_iff.mp hpre_clopen |>.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨1, h1⟩)
    have h0 : (0 : unitInterval) ∈ path ⁻¹' Set.range (Sum.inl : X → X ⊕ W) := by
      rw [huniv]; trivial
    obtain ⟨u, hu⟩ := h0
    have h0eq : H (0, PUnit.unit) = e (i PUnit.unit) := H.apply_zero PUnit.unit
    change Sum.inl u = H (0, PUnit.unit) at hu
    rw [h0eq] at hu
    simpa [Subsingleton.elim u PUnit.unit] using hu.symm
  have he_const : ∀ y : Y, e y = Sum.inl PUnit.unit := by
    have hclopen : IsClopen (e ⁻¹' Set.range (Sum.inl : X → X ⊕ W)) :=
      ⟨isClosed_range_inl.preimage e.continuous, isOpen_range_inl.preimage e.continuous⟩
    have hne : (e ⁻¹' Set.range (Sum.inl : X → X ⊕ W)).Nonempty :=
      ⟨i PUnit.unit, PUnit.unit, he_i.symm⟩
    have huniv : e ⁻¹' Set.range (Sum.inl : X → X ⊕ W) = Set.univ :=
      isClopen_iff.mp hclopen |>.resolve_left (Set.nonempty_iff_ne_empty.mp hne)
    intro y
    have hy : y ∈ e ⁻¹' Set.range (Sum.inl : X → X ⊕ W) := by rw [huniv]; trivial
    obtain ⟨u, hu⟩ := hy
    simpa [Subsingleton.elim u PUnit.unit] using hu.symm
  obtain ⟨H⟩ := hre
  have hre_id : ∀ y : Y, r (e y) = y := by
    intro y
    let γ : C(unitInterval, CoCountReal) :=
      ⟨fun t => (H (t, y)).down,
        continuous_uliftDown.comp (H.continuous.comp (Continuous.prodMk_left y))⟩
    have h01 : γ 0 = γ 1 := continuous_unitInterval_coCountReal_const γ 0 1
    have h0 : H (0, y) = r (e y) := H.map_zero_left y
    have h1 : H (1, y) = y := H.map_one_left y
    change (H (0, y)).down = (H (1, y)).down at h01
    rw [h0, h1] at h01
    exact ULift.ext _ _ h01
  have h0eq : (ULift.up (⟨0⟩ : CoCountReal) : Y) = ULift.up ⟨1⟩ := by
    calc (ULift.up (⟨0⟩ : CoCountReal) : Y) = r (e (ULift.up ⟨0⟩)) := (hre_id _).symm
      _ = r (Sum.inl PUnit.unit) := by rw [he_const]
      _ = r (e (ULift.up ⟨1⟩)) := by rw [he_const]
      _ = ULift.up ⟨1⟩ := hre_id _
  have hval : (0 : ℝ) = 1 := congrArg (fun u : Y => u.down.val) h0eq
  norm_num at hval
