import OMAStatements.S_mo_497861

open OMA.S_mo_497861 Filter Topology

private abbrev L1 := lp (fun _ : ℕ => ℝ) 1

private lemma memℓp_single (n : ℕ) : Memℓp (fun i : ℕ => if i = n then (1 : ℝ) else 0) 1 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
  refine summable_of_ne_finset_zero (s := {n}) fun i hi => ?_
  have hne : i ≠ n := by simpa using hi
  simp [hne]

private noncomputable def eVec (n : ℕ) : L1 :=
  ⟨fun i => if i = n then (1 : ℝ) else 0, memℓp_single n⟩

private lemma eVec_apply (n i : ℕ) : eVec n i = if i = n then (1 : ℝ) else 0 := rfl

private lemma norm_eVec (n : ℕ) : ‖eVec n‖ = 1 := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
  rw [tsum_eq_single n]
  · simp [eVec_apply]
  · intro i hi; simp [eVec_apply, hi]

private lemma summable_norm_L1 (y : L1) : Summable (fun i : ℕ => ‖y i‖) := by
  have h := (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)
  simpa using h

private lemma summable_L1 (y : L1) : Summable (fun i : ℕ => y i) :=
  (summable_norm_L1 y).of_norm

private lemma norm_L1_eq_tsum (y : L1) : ‖y‖ = ∑' i : ℕ, ‖y i‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
  simp

private noncomputable def eStar (n : ℕ) : StrongDual ℝ L1 :=
  LinearMap.mkContinuous
    { toFun := fun y => y n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun y => by
      change ‖y n‖ ≤ 1 * ‖y‖
      rw [one_mul]
      exact lp.norm_apply_le_norm one_ne_zero y n)

private lemma eStar_apply (n : ℕ) (y : L1) : eStar n y = y n := rfl

private noncomputable def oneCLM : StrongDual ℝ L1 :=
  LinearMap.mkContinuous
    { toFun := fun y => ∑' i : ℕ, y i
      map_add' := fun x y => (summable_L1 x).tsum_add (summable_L1 y)
      map_smul' := fun c x => by
        change (∑' i : ℕ, c * x i) = c * ∑' i : ℕ, x i
        exact tsum_mul_left }
    1
    (fun y => by
      rw [one_mul, norm_L1_eq_tsum]
      exact norm_tsum_le_tsum_norm (summable_norm_L1 y))

private lemma oneCLM_eVec (n : ℕ) : oneCLM (eVec n) = 1 := by
  change (∑' i : ℕ, eVec n i) = 1
  rw [tsum_eq_single n]
  · simp [eVec_apply]
  · intro i hi; simp [eVec_apply, hi]

private lemma sum_eVec_apply (a : ℕ → ℝ) (n j : ℕ) :
    (∑ i ∈ Finset.range n, a i • eVec i) j = if j < n then a j else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    change (∑ i ∈ Finset.range n, a i • eVec i) j + a n * eVec n j = _
    rw [ih, eVec_apply]
    by_cases h1 : j < n
    · have h2 : j < n + 1 := by omega
      have hne : j ≠ n := by omega
      simp [h1, h2, hne]
    · by_cases h2 : j = n
      · subst h2; simp
      · have h3 : ¬ (j < n + 1) := by omega
        simp [h1, h2, h3]

private lemma tendsto_partial_sum_L1 (y : L1) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, (y i) • eVec i) atTop (𝓝 y) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ n : ℕ, ‖(∑ i ∈ Finset.range n, (y i) • eVec i) - y‖ =
      (∑' i : ℕ, ‖y i‖) - ∑ i ∈ Finset.range n, ‖y i‖ := by
    intro n
    rw [norm_L1_eq_tsum]
    have hpt : ∀ i : ℕ, ‖((∑ k ∈ Finset.range n, (y k) • eVec k) - y) i‖ =
        if i < n then 0 else ‖y i‖ := by
      intro i
      change ‖(∑ k ∈ Finset.range n, (y k) • eVec k) i - y i‖ = _
      rw [sum_eVec_apply]
      split_ifs <;> simp
    simp_rw [hpt]
    have hsplit := (summable_norm_L1 y).sum_add_tsum_nat_add n
    have htail : (∑' i : ℕ, if i < n then (0 : ℝ) else ‖y i‖) = ∑' i : ℕ, ‖y (i + n)‖ := by
      have h1 : Summable (fun i : ℕ => if i < n then (0 : ℝ) else ‖y i‖) :=
        (summable_norm_L1 y).of_nonneg_of_le (fun i => by split_ifs <;> positivity)
          (fun i => by split_ifs <;> simp)
      have h2 := h1.sum_add_tsum_nat_add n
      have hzero : (∑ i ∈ Finset.range n, if i < n then (0 : ℝ) else ‖y i‖) = 0 :=
        Finset.sum_eq_zero fun i hi => if_pos (Finset.mem_range.mp hi)
      rw [hzero, zero_add] at h2
      rw [← h2]
      refine tsum_congr fun i => ?_
      exact if_neg (by omega)
    rw [htail]
    linarith
  simp_rw [hnorm]
  have ht := (summable_norm_L1 y).hasSum.tendsto_sum_nat
  simpa [sub_self] using (tendsto_const_nhds (x := ∑' i : ℕ, ‖y i‖)).sub ht

private lemma eVec_isBasicSeq : IsBasicSeq ℝ eVec := by
  intro y _
  refine ⟨fun i => y i, tendsto_partial_sum_L1 y, ?_⟩
  intro a ha
  ext j
  have hev := (eStar j).continuous.continuousAt.tendsto.comp ha
  have hconst : ∀ᶠ n in atTop, eStar j (∑ i ∈ Finset.range n, a i • eVec i) = a j := by
    filter_upwards [Filter.eventually_gt_atTop j] with n hn
    rw [eStar_apply, sum_eVec_apply, if_pos hn]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm)) hev

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497861.main) := by
  intro hmain
  have hws := hmain ℝ L1 eVec eVec_isBasicSeq
  let φ : ℕ → WeakDual ℝ (StrongDual ℝ L1) :=
    fun n => StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℝ L1 (eVec n))
  -- Step 1: oneCLM is not in the norm-closed span of {eStar n}
  let W : Submodule ℝ (StrongDual ℝ L1) := (Submodule.span ℝ (Set.range eStar)).topologicalClosure
  have hvan : ∀ h ∈ Submodule.span ℝ (Set.range eStar), ∃ N : ℕ, ∀ n ≥ N, h (eVec n) = 0 := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨m, rfl⟩
      refine ⟨m + 1, fun n hn => ?_⟩
      rw [eStar_apply, eVec_apply, if_neg (by omega)]
    | zero => exact ⟨0, fun _ _ => rfl⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨Nx, hNx⟩; rcases ihy with ⟨Ny, hNy⟩
      exact ⟨max Nx Ny, fun n hn => by
        simp [hNx n ((le_max_left _ _).trans hn), hNy n ((le_max_right _ _).trans hn)]⟩
    | smul c x _ ihx =>
      rcases ihx with ⟨Nx, hNx⟩
      exact ⟨Nx, fun n hn => by simp [hNx n hn]⟩
  have hone_notMem : oneCLM ∉ (W : Set (StrongDual ℝ L1)) := by
    intro hmem
    have hmem' : oneCLM ∈ closure (Submodule.span ℝ (Set.range eStar) : Set (StrongDual ℝ L1)) := hmem
    rw [Metric.mem_closure_iff] at hmem'
    obtain ⟨h, hh, hdist⟩ := hmem' 1 zero_lt_one
    obtain ⟨N, hN⟩ := hvan h hh
    have hle : (1 : ℝ) ≤ ‖oneCLM - h‖ := by
      have h1 : ‖(oneCLM - h) (eVec N)‖ ≤ ‖oneCLM - h‖ * ‖eVec N‖ := (oneCLM - h).le_opNorm (eVec N)
      have heval : (oneCLM - h) (eVec N) = 1 := by
        simp [oneCLM_eVec, hN N le_rfl]
      rw [heval, norm_eVec, mul_one, norm_one] at h1
      exact h1
    rw [dist_eq_norm] at hdist
    linarith
  -- Step 2: Hahn-Banach gives F ∈ (L1)** vanishing on W with F(oneCLM) ≠ 0
  obtain ⟨F, u, hFu, huF⟩ := geometric_hahn_banach_closed_point W.convex
    (Submodule.span ℝ (Set.range eStar)).isClosed_topologicalClosure hone_notMem
  have hF_zero_W : ∀ w ∈ W, F w = 0 := by
    intro w hw
    by_contra hne
    let t : ℝ := (u + 1) / F w
    have htw : t • w ∈ W := W.smul_mem t hw
    have hlt := hFu (t • w) htw
    rw [map_smul, smul_eq_mul] at hlt
    have hmul : t * F w = u + 1 := div_mul_cancel₀ (u + 1) hne
    linarith
  have hF_eStar : ∀ n : ℕ, F (eStar n) = 0 := fun n =>
    hF_zero_W (eStar n) (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩))
  have hF_one : F oneCLM ≠ 0 := by
    have h0 : (0 : ℝ) < u := by simpa using hFu 0 W.zero_mem
    linarith
  -- Step 3: StrongDual.toWeakDual F is in the weak*-closure of span(range φ)
  have hF_mem : StrongDual.toWeakDual F ∈ closure (Submodule.span ℝ (Set.range φ) : Set (WeakDual ℝ (StrongDual ℝ L1))) := by
    have happrox : ∀ s : Finset (StrongDual ℝ L1),
        ∃ H ∈ Submodule.span ℝ (Set.range φ), ∀ g ∈ s, H g = StrongDual.toWeakDual F g := by
      intro s
      classical
      let Sspan := Submodule.span ℝ (Set.range eVec)
      let T : Sspan →ₗ[ℝ] (s → ℝ) :=
        { toFun := fun y g => g.1 y.1
          map_add' := fun x y => by ext g; exact map_add g.1 x.1 y.1
          map_smul' := fun c x => by ext g; exact map_smul g.1 c x.1 }
      let v : s → ℝ := fun g => F g.1
      have hv : v ∈ LinearMap.range T := by
        by_contra hnot
        obtain ⟨L, hLv, hLker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
        let G : StrongDual ℝ L1 := ∑ g : s, L (Pi.single (M := fun _ : s => ℝ) g (1 : ℝ)) • g.1
        have hGe : ∀ n : ℕ, G (eVec n) = 0 := by
          intro n
          have hsum : G (eVec n) = L (T ⟨eVec n, Submodule.subset_span ⟨n, rfl⟩⟩) := by
            have hdecomp : T ⟨eVec n, Submodule.subset_span ⟨n, rfl⟩⟩ =
                ∑ g : s, (g.1 (eVec n)) • Pi.single (M := fun _ : s => ℝ) g (1 : ℝ) := by
              ext g
              simp [T, Finset.sum_apply, Pi.single_apply]
            rw [hdecomp, map_sum]
            simp only [G, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
              Pi.smul_apply, smul_eq_mul, map_smul]
            refine Finset.sum_congr rfl fun g _ => mul_comm _ _
          rw [hsum]
          have hmem : L (T ⟨eVec n, Submodule.subset_span ⟨n, rfl⟩⟩) ∈ Submodule.map L (LinearMap.range T) :=
            ⟨T ⟨eVec n, Submodule.subset_span ⟨n, rfl⟩⟩, ⟨⟨eVec n, Submodule.subset_span ⟨n, rfl⟩⟩, rfl⟩, rfl⟩
          rw [hLker] at hmem
          exact hmem
        have hG0 : G = 0 := by
          ext y
          have ht : Tendsto (fun n => G (∑ i ∈ Finset.range n, (y i) • eVec i)) atTop (𝓝 (G y)) :=
            G.continuous.continuousAt.tendsto.comp (tendsto_partial_sum_L1 y)
          have hzero : ∀ n, G (∑ i ∈ Finset.range n, (y i) • eVec i) = 0 := fun n => by
            rw [map_sum]
            exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hGe i, smul_zero]
          simp_rw [hzero] at ht
          exact tendsto_nhds_unique ht tendsto_const_nhds
        have hFG : F G = L v := by
          have hv_decomp : v = ∑ g : s, (F g.1) • Pi.single (M := fun _ : s => ℝ) g (1 : ℝ) := by
            ext g
            simp [v, Finset.sum_apply, Pi.single_apply]
          conv_rhs => rw [hv_decomp, map_sum]
          simp only [G, map_sum, map_smul, smul_eq_mul]
          refine Finset.sum_congr rfl fun g _ => mul_comm _ _
        rw [hG0, map_zero] at hFG
        exact hLv hFG.symm
      obtain ⟨⟨y, hy⟩, hyT⟩ := hv
      let emb : L1 →ₗ[ℝ] WeakDual ℝ (StrongDual ℝ L1) :=
        StrongDual.toWeakDual.toLinearMap.comp (NormedSpace.inclusionInDoubleDual ℝ L1).toLinearMap
      refine ⟨emb y, ?_, ?_⟩
      · have hmem : emb y ∈ Submodule.map emb (Submodule.span ℝ (Set.range eVec)) := ⟨y, hy, rfl⟩
        rw [Submodule.map_span, ← Set.range_comp] at hmem
        exact hmem
      · intro g hg
        have := congrFun hyT ⟨g, hg⟩
        simpa [emb, T, v] using this
    choose H hHmem hHeq using happrox
    refine mem_closure_of_tendsto (f := H) (b := atTop) ?_ (Eventually.of_forall hHmem)
    rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
    intro g
    have hev : ∀ᶠ s : Finset (StrongDual ℝ L1) in atTop, H s g = StrongDual.toWeakDual F g := by
      filter_upwards [Filter.eventually_ge_atTop ({g} : Finset (StrongDual ℝ L1))] with s hs
      exact hHeq s g (hs (Finset.mem_singleton_self g))
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  -- Step 4: Any weak*-expansion of F must have all coefficients 0, contradicting F(oneCLM) ≠ 0
  obtain ⟨a, ha, _⟩ := hws (StrongDual.toWeakDual F) hF_mem
  have ha_zero : ∀ j : ℕ, a j = 0 := by
    intro j
    have hev := (WeakDual.eval_continuous (eStar j)).continuousAt.tendsto.comp ha
    have hsum : ∀ m, (∑ i ∈ Finset.range m, a i • φ i) (eStar j) =
        ∑ i ∈ Finset.range m, a i * (eStar j (eVec i)) := by
      intro m
      induction m with
      | zero => simp; rfl
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        change (∑ i ∈ Finset.range m, a i • φ i) (eStar j) + a m * (eStar j (eVec m)) = _
        rw [ih]
    have hconst : ∀ᶠ n in atTop, (∑ i ∈ Finset.range n, a i • φ i) (eStar j) = a j := by
      filter_upwards [Filter.eventually_gt_atTop j] with n hn
      rw [hsum n, Finset.sum_eq_single j]
      · simp [eStar_apply, eVec_apply]
      · intro i _ hij; simp [eStar_apply, eVec_apply, hij.symm]
      · intro hnj; exact absurd (Finset.mem_range.mpr hn) hnj
    have heq := tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm)) hev
    rw [heq]
    exact hF_eStar j
  have hev1 : Tendsto (fun n => (∑ i ∈ Finset.range n, a i • φ i) oneCLM) atTop (𝓝 (F oneCLM)) :=
    (WeakDual.eval_continuous oneCLM).continuousAt.tendsto.comp ha
  have hzero1 : ∀ n : ℕ, (∑ i ∈ Finset.range n, a i • φ i) oneCLM = 0 := by
    intro n
    simp [ha_zero]
    rfl
  simp_rw [hzero1] at hev1
  exact hF_one (tendsto_nhds_unique hev1 tendsto_const_nhds)
