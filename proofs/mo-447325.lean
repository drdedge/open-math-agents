import OMAStatements.S_mo_447325

open OMA.S_mo_447325

private noncomputable def sqrtSum (g : ℝ →₀ ℝ) : ℝ :=
  ∑ t ∈ g.support, Real.sqrt (g t)

private lemma sqrtSum_eq_sum_of_subset {g : ℝ →₀ ℝ} {S : Finset ℝ} (hS : g.support ⊆ S) :
    sqrtSum g = ∑ t ∈ S, Real.sqrt (g t) := by
  unfold sqrtSum
  apply Finset.sum_subset hS
  intro t _ ht
  rw [Finsupp.notMem_support_iff.mp ht, Real.sqrt_zero]

private lemma sqrtSum_sq_superadd {g h : ℝ →₀ ℝ}
    (hg : ∀ t, 0 ≤ g t) (hh : ∀ t, 0 ≤ h t) :
    (sqrtSum g) ^ 2 + (sqrtSum h) ^ 2 ≤ (sqrtSum (g + h)) ^ 2 := by
  classical
  let S := g.support ∪ h.support
  have hgS : g.support ⊆ S := Finset.subset_union_left
  have hhS : h.support ⊆ S := Finset.subset_union_right
  have hghS : (g + h).support ⊆ S := Finsupp.support_add
  rw [sqrtSum_eq_sum_of_subset hgS, sqrtSum_eq_sum_of_subset hhS, sqrtSum_eq_sum_of_subset hghS]
  rw [sq, sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  have h1 : 0 ≤ Real.sqrt (g s) * Real.sqrt (g t) + Real.sqrt (h s) * Real.sqrt (h t) := by
    positivity
  have h2 : 0 ≤ Real.sqrt ((g + h) s) * Real.sqrt ((g + h) t) := by
    positivity
  have hsq :
      (Real.sqrt (g s) * Real.sqrt (g t) + Real.sqrt (h s) * Real.sqrt (h t)) ^ 2 ≤
      (Real.sqrt ((g + h) s) * Real.sqrt ((g + h) t)) ^ 2 := by
    simp only [Finsupp.add_apply]
    have hsq1 : (Real.sqrt (g s)) ^ 2 = g s := Real.sq_sqrt (hg s)
    have hsq2 : (Real.sqrt (g t)) ^ 2 = g t := Real.sq_sqrt (hg t)
    have hsq3 : (Real.sqrt (h s)) ^ 2 = h s := Real.sq_sqrt (hh s)
    have hsq4 : (Real.sqrt (h t)) ^ 2 = h t := Real.sq_sqrt (hh t)
    have hsq5 : (Real.sqrt (g s + h s)) ^ 2 = g s + h s := Real.sq_sqrt (by linarith [hg s, hh s])
    have hsq6 : (Real.sqrt (g t + h t)) ^ 2 = g t + h t := Real.sq_sqrt (by linarith [hg t, hh t])
    have hdiff :
        (Real.sqrt (g s + h s) * Real.sqrt (g t + h t)) ^ 2 -
        (Real.sqrt (g s) * Real.sqrt (g t) + Real.sqrt (h s) * Real.sqrt (h t)) ^ 2 =
        (Real.sqrt (g s) * Real.sqrt (h t) - Real.sqrt (h s) * Real.sqrt (g t)) ^ 2 := by
      calc (Real.sqrt (g s + h s) * Real.sqrt (g t + h t)) ^ 2 -
            (Real.sqrt (g s) * Real.sqrt (g t) + Real.sqrt (h s) * Real.sqrt (h t)) ^ 2
          = (Real.sqrt (g s + h s)) ^ 2 * (Real.sqrt (g t + h t)) ^ 2 -
            ((Real.sqrt (g s)) ^ 2 * (Real.sqrt (g t)) ^ 2 +
              2 * Real.sqrt (g s) * Real.sqrt (g t) * Real.sqrt (h s) * Real.sqrt (h t) +
              (Real.sqrt (h s)) ^ 2 * (Real.sqrt (h t)) ^ 2) := by ring
        _ = (g s + h s) * (g t + h t) -
            (g s * g t + 2 * Real.sqrt (g s) * Real.sqrt (g t) * Real.sqrt (h s) * Real.sqrt (h t) +
              h s * h t) := by rw [hsq1, hsq2, hsq3, hsq4, hsq5, hsq6]
        _ = g s * h t + h s * g t -
            2 * Real.sqrt (g s) * Real.sqrt (g t) * Real.sqrt (h s) * Real.sqrt (h t) := by ring
        _ = (Real.sqrt (g s)) ^ 2 * (Real.sqrt (h t)) ^ 2 +
            (Real.sqrt (h s)) ^ 2 * (Real.sqrt (g t)) ^ 2 -
            2 * Real.sqrt (g s) * Real.sqrt (g t) * Real.sqrt (h s) * Real.sqrt (h t) := by
              rw [hsq1, hsq2, hsq3, hsq4]
        _ = (Real.sqrt (g s) * Real.sqrt (h t) - Real.sqrt (h s) * Real.sqrt (g t)) ^ 2 := by ring
    nlinarith [sq_nonneg (Real.sqrt (g s) * Real.sqrt (h t) - Real.sqrt (h s) * Real.sqrt (g t))]
  nlinarith

private lemma sqrtSum_smul {c : ℝ} (hc : 0 ≤ c) (g : ℝ →₀ ℝ) :
    sqrtSum (c • g) = Real.sqrt c * sqrtSum g := by
  classical
  have hsub : (c • g).support ⊆ g.support := Finsupp.support_smul
  rw [sqrtSum_eq_sum_of_subset hsub]
  unfold sqrtSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Real.sqrt_mul hc]

private noncomputable def counterCone : Cone ExampleSpace where
  carrier := {p | 0 ≤ p.1 ∧ (∀ t, 0 ≤ p.2 t) ∧ p.1 ≤ (sqrtSum p.2) ^ 2}
  zero_mem := by
    refine ⟨le_rfl, fun _ => le_rfl, ?_⟩
    simp [sqrtSum]
  add_mem := by
    rintro ⟨a, g⟩ ⟨b, h⟩ ⟨ha, hg, hag⟩ ⟨hb, hh, hbh⟩
    dsimp only at ha hg hag hb hh hbh
    refine ⟨by change 0 ≤ a + b; linarith,
      fun t => by change 0 ≤ g t + h t; linarith [hg t, hh t], ?_⟩
    change a + b ≤ (sqrtSum (g + h)) ^ 2
    have hsup := sqrtSum_sq_superadd hg hh
    linarith
  smul_mem := by
    rintro c ⟨a, g⟩ hc ⟨ha, hg, hag⟩
    dsimp only at ha hg hag
    refine ⟨by change 0 ≤ c * a; exact mul_nonneg hc ha,
      fun t => by change 0 ≤ c * g t; exact mul_nonneg hc (hg t), ?_⟩
    change c * a ≤ (sqrtSum (c • g)) ^ 2
    rw [sqrtSum_smul hc g, mul_pow, Real.sq_sqrt hc]
    exact mul_le_mul_of_nonneg_left hag hc
  pointed := by
    rintro ⟨a, g⟩ ⟨ha, hg, _⟩ ⟨hna, hng, _⟩
    dsimp only at ha hg hna hng
    change 0 ≤ -a at hna
    have ha0 : a = 0 := by linarith
    have hg0 : g = 0 := by
      ext t
      have ht1 : 0 ≤ g t := hg t
      have ht2 : 0 ≤ -(g t) := hng t
      change g t = 0
      linarith
    exact Prod.ext ha0 hg0

theorem OMA.solution : type_of% @OMA.S_mo_447325.main := by
  constructor
  · intro V _ _ C hdet
    constructor
    · intro x y harch
      apply hdet
      intro f hf
      by_contra hlt
      push_neg at hlt
      obtain ⟨n, hn⟩ := exists_nat_gt (f y / (-f x))
      have hmem := harch n
      have hpos := hf _ hmem
      rw [map_add, map_smul, smul_eq_mul] at hpos
      have hneg : 0 < -f x := by linarith
      have hmul : f y < (n : ℝ) * (-f x) := (div_lt_iff₀ hneg).mp hn
      linarith
    · intro x hx
      have hxC : x ∈ C.carrier := hdet x (fun f hf => (hx f hf).ge)
      have hnxC : -x ∈ C.carrier := hdet (-x) (fun f hf => by rw [map_neg, hx f hf, neg_zero])
      exact C.pointed hxC hnxC
  · refine ⟨counterCone, ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨a, g⟩ ⟨b, h⟩ harch
      have ha : 0 ≤ a := by
        by_contra hlt
        push_neg at hlt
        obtain ⟨n, hn⟩ := exists_nat_gt (b / (-a))
        have h1 := (harch n).1
        change 0 ≤ b + (n : ℝ) * a at h1
        have hmul : b < (n : ℝ) * (-a) := (div_lt_iff₀ (by linarith)).mp hn
        linarith
      have hg : ∀ t, 0 ≤ g t := by
        intro t
        by_contra hlt
        push_neg at hlt
        obtain ⟨n, hn⟩ := exists_nat_gt (h t / (-g t))
        have h1 := (harch n).2.1 t
        change 0 ≤ h t + (n : ℝ) * g t at h1
        have hmul : h t < (n : ℝ) * (-g t) := (div_lt_iff₀ (by linarith)).mp hn
        linarith
      refine ⟨ha, hg, ?_⟩
      classical
      let S := h.support ∪ g.support
      have hle : ∀ n : ℕ, 1 ≤ n →
          b / (n : ℝ) + a ≤ (∑ t ∈ S, Real.sqrt (h t / (n : ℝ) + g t)) ^ 2 := by
        intro n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have h1 := (harch n).2.2
        change b + (n : ℝ) * a ≤ (sqrtSum (h + (n : ℝ) • g)) ^ 2 at h1
        have hsub : (h + (n : ℝ) • g).support ⊆ S := by
          intro t ht
          have hmem := Finsupp.support_add ht
          rcases Finset.mem_union.mp hmem with hmem1 | hmem2
          · exact Finset.mem_union_left _ hmem1
          · exact Finset.mem_union_right _ (Finsupp.support_smul hmem2)
        rw [sqrtSum_eq_sum_of_subset hsub] at h1
        have hdiv : (b + (n : ℝ) * a) / (n : ℝ) ≤
            (∑ t ∈ S, Real.sqrt ((h + (n : ℝ) • g) t)) ^ 2 / (n : ℝ) :=
          div_le_div_of_nonneg_right h1 hn_pos.le
        have hlhs : (b + (n : ℝ) * a) / (n : ℝ) = b / (n : ℝ) + a := by
          field_simp [hn_pos.ne']
        have hrhs : (∑ t ∈ S, Real.sqrt ((h + (n : ℝ) • g) t)) ^ 2 / (n : ℝ) =
            (∑ t ∈ S, Real.sqrt (h t / (n : ℝ) + g t)) ^ 2 := by
          rw [← Real.sq_sqrt hn_pos.le, ← div_pow, Finset.sum_div]
          congr 1
          apply Finset.sum_congr rfl
          intro t _
          rw [← Real.sqrt_div (by
            rw [Real.sq_sqrt hn_pos.le]
            exact (harch n).2.1 t)]
          congr 1
          simp only [Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          rw [Real.sq_sqrt hn_pos.le]
          field_simp [hn_pos.ne']
        rw [hlhs, hrhs] at hdiv
        exact hdiv
      have htend_lhs : Filter.Tendsto (fun n : ℕ => b / (n : ℝ) + a) Filter.atTop (nhds (0 + a)) := by
        exact (tendsto_const_div_atTop_nhds_zero_nat b).add tendsto_const_nhds
      rw [zero_add] at htend_lhs
      have htend_rhs : Filter.Tendsto
          (fun n : ℕ => (∑ t ∈ S, Real.sqrt (h t / (n : ℝ) + g t)) ^ 2)
          Filter.atTop (nhds ((∑ t ∈ S, Real.sqrt (0 + g t)) ^ 2)) := by
        apply Filter.Tendsto.pow
        apply tendsto_finset_sum
        intro t _
        exact ((tendsto_const_div_atTop_nhds_zero_nat (h t)).add tendsto_const_nhds).sqrt
      simp only [zero_add] at htend_rhs
      have hres := le_of_tendsto_of_tendsto htend_lhs htend_rhs
        (Filter.eventually_atTop.mpr ⟨1, hle⟩)
      rw [← sqrtSum_eq_sum_of_subset (Finset.subset_union_right : g.support ⊆ S)] at hres
      exact hres
    · rintro ⟨a, g⟩ hzero
      have ha0 : a = 0 := by
        let f0 : ExampleSpace →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (ℝ →₀ ℝ)
        have hf0 : Positive counterCone f0 := fun p hp => hp.1
        exact hzero f0 hf0
      have hg0 : g = 0 := by
        ext t
        let ft : ExampleSpace →ₗ[ℝ] ℝ :=
          (Finsupp.lapply t).comp (LinearMap.snd ℝ ℝ (ℝ →₀ ℝ))
        have hft : Positive counterCone ft := fun p hp => hp.2.1 t
        exact hzero ft hft
      exact Prod.ext ha0 hg0
    · intro hdet
      have hmem : ((1 : ℝ), (0 : ℝ →₀ ℝ)) ∈ counterCone.carrier := by
        apply hdet
        intro f hf
        let α : ℝ := f (1, 0)
        let β : ℝ → ℝ := fun t => f (0, Finsupp.single t 1)
        have hβ_nonneg : ∀ t, 0 ≤ β t := by
          intro t
          apply hf
          refine ⟨le_rfl, fun s => ?_, by positivity⟩
          by_cases hst : t = s
          · subst hst; simp
          · rw [Finsupp.single_eq_of_ne (Ne.symm hst)]
        have hunion : (Set.univ : Set ℝ) = ⋃ M : ℕ, {t : ℝ | β t ≤ (M : ℝ)} := by
          ext t
          simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_setOf_eq, true_iff]
          exact exists_nat_ge (β t)
        have hexM : ∃ M : ℕ, ({t : ℝ | β t ≤ (M : ℝ)}).Infinite := by
          by_contra hall
          push_neg at hall
          have hcnt : (Set.univ : Set ℝ).Countable := by
            rw [hunion]
            exact Set.countable_iUnion (fun M => (hall M).countable)
          exact Cardinal.not_countable_real hcnt
        obtain ⟨M, hMinf⟩ := hexM
        change 0 ≤ α
        by_contra hlt
        push_neg at hlt
        obtain ⟨k, hk⟩ := exists_nat_gt ((M : ℝ) / (-α))
        have hk_pos : 0 < k := by
          have : (0 : ℝ) ≤ (M : ℝ) / (-α) := div_nonneg (Nat.cast_nonneg M) (by linarith)
          exact_mod_cast (this.trans_lt hk)
        obtain ⟨F, hFsub, hFcard⟩ := hMinf.exists_subset_card_eq k
        let g : ℝ →₀ ℝ := ∑ t ∈ F, Finsupp.single t (1 / ((k : ℝ) ^ 2))
        have hg_apply : ∀ s, g s = if s ∈ F then 1 / ((k : ℝ) ^ 2) else 0 := by
          intro s
          simp only [g, Finsupp.finset_sum_apply]
          by_cases hs : s ∈ F
          · rw [if_pos hs, Finset.sum_eq_single s]
            · simp
            · intro t _ hts; exact Finsupp.single_eq_of_ne (Ne.symm hts)
            · intro hns; exact absurd hs hns
          · rw [if_neg hs]
            apply Finset.sum_eq_zero
            intro t ht
            exact Finsupp.single_eq_of_ne (fun h => hs (h.symm ▸ ht))
        have hg_mem : ((1 : ℝ), g) ∈ counterCone.carrier := by
          refine ⟨by norm_num, fun s => by rw [hg_apply]; split_ifs <;> positivity, ?_⟩
          have hsub : g.support ⊆ F := by
            intro s hs
            rw [Finsupp.mem_support_iff, hg_apply] at hs
            by_contra hns
            rw [if_neg hns] at hs
            exact hs rfl
          rw [sqrtSum_eq_sum_of_subset hsub]
          have hsum : ∑ t ∈ F, Real.sqrt (g t) = 1 := by
            have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
            calc ∑ t ∈ F, Real.sqrt (g t)
                = ∑ _t ∈ F, (1 / (k : ℝ)) := by
                  apply Finset.sum_congr rfl
                  intro t ht
                  rw [hg_apply, if_pos ht, Real.sqrt_div zero_le_one, Real.sqrt_one,
                    Real.sqrt_sq hk_r.le]
              _ = (F.card : ℝ) * (1 / (k : ℝ)) := by simp
              _ = (k : ℝ) * (1 / (k : ℝ)) := by rw [hFcard]
              _ = 1 := by field_simp [hk_r.ne']
          rw [hsum]; norm_num
        have hpos := hf _ hg_mem
        have hdecomp : ((1 : ℝ), g) = ((1 : ℝ), (0 : ℝ →₀ ℝ)) +
            ∑ t ∈ F, (1 / ((k : ℝ) ^ 2)) • ((0 : ℝ), Finsupp.single t (1 : ℝ)) := by
          apply Prod.ext
          · simp only [Prod.fst_add, Prod.fst_sum]
            have h0 : ∀ c : ℝ, ((1 / (k : ℝ) ^ 2) • ((0 : ℝ), Finsupp.single c (1 : ℝ))).1 = 0 :=
              fun _ => by simp
            simp [h0]
          · simp only [Prod.snd_add, Prod.snd_sum, zero_add, g]
            apply Finset.sum_congr rfl
            intro t _
            ext s
            simp [Finsupp.single_apply]
        rw [hdecomp, map_add, map_sum] at hpos
        have hsum_le : ∑ t ∈ F, f ((1 / ((k : ℝ) ^ 2)) • ((0 : ℝ), Finsupp.single t (1 : ℝ))) ≤
            (M : ℝ) / (k : ℝ) := by
          have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
          calc ∑ t ∈ F, f ((1 / ((k : ℝ) ^ 2)) • ((0 : ℝ), Finsupp.single t (1 : ℝ)))
              = ∑ t ∈ F, (1 / ((k : ℝ) ^ 2)) * β t := by
                apply Finset.sum_congr rfl
                intro t _
                rw [map_smul, smul_eq_mul]
            _ ≤ ∑ _t ∈ F, (1 / ((k : ℝ) ^ 2)) * (M : ℝ) := by
                apply Finset.sum_le_sum
                intro t ht
                exact mul_le_mul_of_nonneg_left (hFsub ht) (by positivity)
            _ = (k : ℝ) * ((1 / ((k : ℝ) ^ 2)) * (M : ℝ)) := by simp [hFcard]
            _ = (M : ℝ) / (k : ℝ) := by field_simp [hk_r.ne']
        have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
        have hMlt : (M : ℝ) / (k : ℝ) < -α := by
          rw [div_lt_iff₀ hk_r]
          have := (div_lt_iff₀ (by linarith : 0 < -α)).mp hk
          linarith
        linarith
      have hbad := hmem.2.2
      simp [sqrtSum] at hbad
      linarith
