import OMAStatements.S_mo_337609

open MeasureTheory
open scoped ENNReal Topology

private structure DisjLines where
  idx : ℝ
  val : ℝ

private noncomputable instance : MetricSpace DisjLines where
  dist a b := if a.idx = b.idx then min |a.val - b.val| 1 else 1
  dist_self a := by simp
  dist_comm a b := by
    by_cases h : a.idx = b.idx
    · simp [h, abs_sub_comm]
    · have h' : b.idx ≠ a.idx := Ne.symm h
      simp [h, h']
  dist_triangle a b c := by
    by_cases hab : a.idx = b.idx
    · by_cases hbc : b.idx = c.idx
      · have hac : a.idx = c.idx := hab.trans hbc
        simp only [hab, hbc, hac, ↓reduceIte]
        have htri : |a.val - c.val| ≤ |a.val - b.val| + |b.val - c.val| := abs_sub_le _ _ _
        have h1 : 0 ≤ min |a.val - b.val| 1 := le_min (abs_nonneg _) zero_le_one
        have h2 : 0 ≤ min |b.val - c.val| 1 := le_min (abs_nonneg _) zero_le_one
        rcases le_total |a.val - b.val| 1 with hle1 | hge1
        · rcases le_total |b.val - c.val| 1 with hle2 | hge2
          · rw [min_eq_left hle1, min_eq_left hle2]
            exact le_trans (min_le_left _ _) htri
          · rw [min_eq_right hge2]
            exact le_trans (min_le_right _ _) (by linarith)
        · rw [min_eq_right hge1]
          exact le_trans (min_le_right _ _) (by linarith)
      · have hac : a.idx ≠ c.idx := fun h => hbc (hab.symm.trans h)
        simp only [hab, hbc, hac, ↓reduceIte]
        have h1 : 0 ≤ min |a.val - b.val| 1 := le_min (abs_nonneg _) zero_le_one
        linarith
    · simp only [hab, ↓reduceIte]
      have hmin_ac : min |a.val - c.val| 1 ≤ 1 := min_le_right _ _
      have hmin_bc : 0 ≤ min |b.val - c.val| 1 := le_min (abs_nonneg _) zero_le_one
      split_ifs <;> linarith
  eq_of_dist_eq_zero {a b} h := by
    by_cases hab : a.idx = b.idx
    · simp only [hab, ↓reduceIte] at h
      have hval : |a.val - b.val| = 0 := by
        rcases le_total |a.val - b.val| 1 with hle | hge
        · rwa [min_eq_left hle] at h
        · rw [min_eq_right hge] at h; norm_num at h
      have hveq : a.val = b.val := sub_eq_zero.mp (abs_eq_zero.mp hval)
      cases a; cases b; simp only at hab hveq; subst hab; subst hveq; rfl
    · simp only [hab, ↓reduceIte] at h
      norm_num at h

private def fiberEmb (i : ℝ) : ℝ → DisjLines := fun x => ⟨i, x⟩

private lemma continuous_fiberEmb (i : ℝ) : Continuous (fiberEmb i) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  change (if i = i then min |y - x| 1 else 1) < ε
  simp only [↓reduceIte]
  exact lt_of_le_of_lt (min_le_left _ _) hy

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337609.main) := by
  intro hall
  letI : MeasurableSpace DisjLines := borel DisjLines
  haveI : BorelSpace DisjLines := ⟨rfl⟩
  let μ : Measure DisjLines := Measure.sum (fun i : ℝ => (volume : Measure ℝ).map (fiberEmb i))
  have hmeas_emb : ∀ i : ℝ, Measurable (fiberEmb i) :=
    fun i => (continuous_fiberEmb i).measurable
  haveI hloc : IsLocallyFiniteMeasure μ := by
    refine ⟨fun p => ?_⟩
    refine ⟨Metric.ball p (1 / 2), Metric.ball_mem_nhds p (by norm_num), ?_⟩
    rw [Measure.sum_apply _ Metric.isOpen_ball.measurableSet]
    have hzero : ∀ i : ℝ, i ≠ p.idx →
        ((volume : Measure ℝ).map (fiberEmb i)) (Metric.ball p (1 / 2)) = 0 := by
      intro i hi
      rw [Measure.map_apply (hmeas_emb i) Metric.isOpen_ball.measurableSet]
      have hempty : fiberEmb i ⁻¹' Metric.ball p (1 / 2) = ∅ := by
        ext x
        simp only [Set.mem_preimage, Metric.mem_ball, Set.mem_empty_iff_false, iff_false, not_lt]
        change (1 / 2 : ℝ) ≤ if i = p.idx then min |x - p.val| 1 else 1
        rw [if_neg hi]
        norm_num
      rw [hempty, measure_empty]
    rw [tsum_eq_single p.idx hzero]
    rw [Measure.map_apply (hmeas_emb p.idx) Metric.isOpen_ball.measurableSet]
    have hsub : fiberEmb p.idx ⁻¹' Metric.ball p (1 / 2) ⊆ Set.Ioo (p.val - 1 / 2) (p.val + 1 / 2) := by
      intro x hx
      rw [Set.mem_preimage, Metric.mem_ball] at hx
      change (if p.idx = p.idx then min |x - p.val| 1 else 1) < 1 / 2 at hx
      simp only [↓reduceIte] at hx
      have habs : |x - p.val| < 1 / 2 := by
        rcases le_total |x - p.val| 1 with hle | hge
        · rwa [min_eq_left hle] at hx
        · rw [min_eq_right hge] at hx; linarith
      rw [abs_lt] at habs
      exact ⟨by linarith, by linarith⟩
    calc volume (fiberEmb p.idx ⁻¹' Metric.ball p (1 / 2))
        ≤ volume (Set.Ioo (p.val - 1 / 2) (p.val + 1 / 2)) := measure_mono hsub
      _ = ENNReal.ofReal ((p.val + 1 / 2) - (p.val - 1 / 2)) := Real.volume_Ioo
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hreg := (hall DisjLines μ).1
  let A : Set DisjLines := {p | p.val = 0}
  have hA_closed : IsClosed A := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro p hp
    have hp0 : p.val ≠ 0 := hp
    refine ⟨min |p.val| (1 / 2), lt_min (abs_pos.mpr hp0) (by norm_num), fun q hq => ?_⟩
    rw [Metric.mem_ball] at hq
    intro hq0
    change q.val = 0 at hq0
    change (if q.idx = p.idx then min |q.val - p.val| 1 else 1) < min |p.val| (1 / 2) at hq
    by_cases hidx : q.idx = p.idx
    · rw [if_pos hidx, hq0, zero_sub, abs_neg] at hq
      have h1 : min |p.val| (1 / 2) ≤ min |p.val| 1 := min_le_min_left _ (by norm_num)
      linarith
    · rw [if_neg hidx] at hq
      have h2 : min |p.val| (1 / 2) ≤ 1 / 2 := min_le_right _ _
      linarith
  have hμA : μ A = 0 := by
    rw [Measure.sum_apply _ hA_closed.measurableSet]
    have h0 : ∀ i : ℝ, ((volume : Measure ℝ).map (fiberEmb i)) A = 0 := by
      intro i
      rw [Measure.map_apply (hmeas_emb i) hA_closed.measurableSet]
      have hpre : fiberEmb i ⁻¹' A = {0} := by
        ext x; simp [fiberEmb, A]
      rw [hpre, Real.volume_singleton]
    simp [h0]
  have hlt1 : μ A < 1 := by rw [hμA]; exact zero_lt_one
  obtain ⟨U, hAU, hUopen, hμU⟩ := hreg.outerRegular hA_closed.measurableSet 1 hlt1
  let S : ℕ → Set ℝ := fun n =>
    {i : ℝ | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ((volume : Measure ℝ).map (fiberEmb i)) U}
  have hunion : (Set.univ : Set ℝ) ⊆ ⋃ n : ℕ, S n := by
    intro i _
    have hiU : fiberEmb i 0 ∈ U := hAU rfl
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUopen (fiberEmb i 0) hiU
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hr (by norm_num : (0 : ℝ) < 1))
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    show ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ((volume : Measure ℝ).map (fiberEmb i)) U
    rw [Measure.map_apply (hmeas_emb i) hUopen.measurableSet]
    have hsub : Set.Ioo (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)) ⊆ fiberEmb i ⁻¹' U := by
      intro x hx
      apply hball
      rw [Metric.mem_ball]
      change (if i = i then min |x - 0| 1 else 1) < r
      simp only [↓reduceIte, sub_zero]
      have hxabs : |x| < 1 / ((n : ℝ) + 1) := abs_lt.mpr hx
      have hn' : 1 / ((n : ℝ) + 1) < min r 1 := by simpa [Nat.cast_add, Nat.cast_one] using hn
      exact lt_of_le_of_lt (min_le_left _ _) (lt_trans hxabs (lt_of_lt_of_le hn' (min_le_left _ _)))
    calc ENNReal.ofReal (1 / ((n : ℝ) + 1))
        ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1) - -(1 / ((n : ℝ) + 1))) := by
          apply ENNReal.ofReal_le_ofReal
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
      _ = volume (Set.Ioo (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))) := Real.volume_Ioo.symm
      _ ≤ volume (fiberEmb i ⁻¹' U) := measure_mono hsub
  have hex_inf : ∃ n : ℕ, (S n).Infinite := by
    by_contra hfin
    push Not at hfin
    have hcnt : (⋃ n : ℕ, S n).Countable := Set.countable_iUnion (fun n => (hfin n).countable)
    have huniv_cnt : (Set.univ : Set ℝ).Countable := hcnt.mono hunion
    exact Cardinal.not_countable_real huniv_cnt
  obtain ⟨n, hSinf⟩ := hex_inf
  obtain ⟨F, hFsub, hFcard⟩ := hSinf.exists_subset_card_eq (n + 2)
  have hsum_le : (∑ i ∈ F, ENNReal.ofReal (1 / ((n : ℝ) + 1))) ≤ μ U := by
    rw [Measure.sum_apply _ hUopen.measurableSet]
    calc ∑ i ∈ F, ENNReal.ofReal (1 / ((n : ℝ) + 1))
        ≤ ∑ i ∈ F, ((volume : Measure ℝ).map (fiberEmb i)) U :=
          Finset.sum_le_sum (fun i hi => hFsub hi)
      _ ≤ ∑' i : ℝ, ((volume : Measure ℝ).map (fiberEmb i)) U := ENNReal.sum_le_tsum F
  have hge1 : (1 : ℝ≥0∞) ≤ ∑ i ∈ F, ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    rw [Finset.sum_const, hFcard, nsmul_eq_mul]
    have hcast : ((n + 2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) + 2) := by
      rw [ENNReal.ofReal_add (Nat.cast_nonneg n) (by norm_num)]
      simp
    rw [hcast, ← ENNReal.ofReal_mul (by positivity)]
    have hone : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
    rw [hone]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    linarith
  exact not_lt_of_ge (le_trans hge1 hsum_le) hμU
