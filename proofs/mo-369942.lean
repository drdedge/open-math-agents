import OMAStatements.S_mo_369942

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_369942.main := by
  intro n U α hU hα_pos _hα_le u ⟨M₀, hM₀⟩ ⟨C₀, hC₀⟩
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict U
  set M := max M₀ 0
  set C := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right C₀ 0
  have hM_ae : ∀ᵐ x ∂μ, |u x| ≤ M :=
    hM₀.mono fun x hx => le_trans hx (le_max_left M₀ 0)
  have hC_ae_prod : ∀ᵐ p ∂(μ.prod μ), |u p.1 - u p.2| ≤ C * ‖p.1 - p.2‖ ^ α :=
    hC₀.mono fun p hp => le_trans hp (mul_le_mul_of_nonneg_right (le_max_left C₀ 0)
      (Real.rpow_nonneg (norm_nonneg _) _))
  have hC_ae : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, |u x - u y| ≤ C * ‖x - y‖ ^ α :=
    Measure.ae_ae_of_ae_prod hC_ae_prod
  have hU_ae : ∀ᵐ x ∂μ, x ∈ U := ae_restrict_mem hU.measurableSet
  let E : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | x ∈ U ∧ |u x| ≤ M ∧ ∀ᵐ y ∂μ, |u x - u y| ≤ C * ‖x - y‖ ^ α}
  have hE_ae : ∀ᵐ x ∂μ, x ∈ E :=
    (hU_ae.and (hM_ae.and hC_ae)).mono fun x ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩
  have h_ae_inter : ∀ {V : Set (EuclideanSpace ℝ (Fin n))}, IsOpen V → V ⊆ U → V.Nonempty →
      ∀ {P : EuclideanSpace ℝ (Fin n) → Prop}, (∀ᵐ y ∂μ, P y) → ∃ y ∈ V, P y := by
    intro V hV hVU hVne P hP
    by_contra hnone
    push Not at hnone
    have hsub : V ⊆ {y | ¬ P y} := fun y hy => hnone y hy
    have hzero : μ V = 0 := measure_mono_null hsub hP
    have hvol : volume V = 0 := by
      have heq : μ V = volume (V ∩ U) := Measure.restrict_apply hV.measurableSet
      rw [Set.inter_eq_left.mpr hVU] at heq
      rw [← heq, hzero]
    exact (hV.measure_pos volume hVne).ne' hvol
  have hE_holder : ∀ x ∈ E, ∀ z ∈ E, |u x - u z| ≤ C * ‖x - z‖ ^ α := by
    intro x hx z hz
    have hseq : ∀ k : ℕ, ∃ y ∈ U ∩ Metric.ball x (1 / ((k : ℝ) + 1)),
        |u x - u y| ≤ C * ‖x - y‖ ^ α ∧ |u z - u y| ≤ C * ‖z - y‖ ^ α := by
      intro k
      have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact h_ae_inter (hU.inter Metric.isOpen_ball) Set.inter_subset_left
        ⟨x, hx.1, Metric.mem_ball_self hkpos⟩ (hx.2.2.and hz.2.2)
    choose y hy_mem hy_x hy_z using hseq
    have hy_tend : Tendsto y atTop (nhds x) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun k hk => ?_⟩
      have hball : dist (y k) x < 1 / ((k : ℝ) + 1) := (hy_mem k).2
      have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      exact lt_of_lt_of_le hball (le_trans hle hN.le)
    have hbound : ∀ k : ℕ, |u x - u z| ≤ C * ‖x - y k‖ ^ α + C * ‖z - y k‖ ^ α := fun k => by
      have htri : |u x - u z| ≤ |u x - u (y k)| + |u z - u (y k)| := by
        have : u x - u z = (u x - u (y k)) - (u z - u (y k)) := by ring
        rw [this]
        exact abs_sub _ _
      linarith [hy_x k, hy_z k]
    have hlim : Tendsto (fun k => C * ‖x - y k‖ ^ α + C * ‖z - y k‖ ^ α) atTop
        (nhds (C * ‖x - x‖ ^ α + C * ‖z - x‖ ^ α)) := by
      have h1 : Tendsto (fun k => ‖x - y k‖) atTop (nhds ‖x - x‖) :=
        (tendsto_const_nhds.sub hy_tend).norm
      have h2 : Tendsto (fun k => ‖z - y k‖) atTop (nhds ‖z - x‖) :=
        (tendsto_const_nhds.sub hy_tend).norm
      have hr1 : Tendsto (fun k => ‖x - y k‖ ^ α) atTop (nhds (‖x - x‖ ^ α)) :=
        h1.rpow_const (Or.inr hα_pos.le)
      have hr2 : Tendsto (fun k => ‖z - y k‖ ^ α) atTop (nhds (‖z - x‖ ^ α)) :=
        h2.rpow_const (Or.inr hα_pos.le)
      exact (tendsto_const_nhds.mul hr1).add (tendsto_const_nhds.mul hr2)
    have hle := ge_of_tendsto hlim (Eventually.of_forall hbound)
    rw [sub_self, norm_zero, Real.zero_rpow hα_pos.ne', mul_zero, zero_add, norm_sub_rev] at hle
    exact hle
  have hex_approx : ∀ x : EuclideanSpace ℝ (Fin n), ∀ k : ℕ,
      ∃ y : EuclideanSpace ℝ (Fin n), x ∈ U → y ∈ E ∧ dist y x < 1 / ((k : ℝ) + 1) := by
    intro x k
    by_cases hxU : x ∈ U
    · have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨y, hyV, hyE⟩ := h_ae_inter (hU.inter Metric.isOpen_ball) Set.inter_subset_left
        ⟨x, hxU, Metric.mem_ball_self hkpos⟩ hE_ae
      exact ⟨y, fun _ => ⟨hyE, hyV.2⟩⟩
    · exact ⟨x, fun h => absurd h hxU⟩
  choose e he using hex_approx
  have he_tend : ∀ x ∈ U, Tendsto (e x) atTop (nhds x) := by
    intro x hxU
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk => ?_⟩
    have hball : dist (e x k) x < 1 / ((k : ℝ) + 1) := (he x k hxU).2
    have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    exact lt_of_lt_of_le hball (le_trans hle hN.le)
  have hu_cauchy : ∀ x ∈ U, CauchySeq (fun k => u (e x k)) := by
    intro x hxU
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hzero : Tendsto (fun k : ℕ => C * (2 / ((k : ℝ) + 1)) ^ α) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => 2 / ((k : ℝ) + 1)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
      have h2 : Tendsto (fun k : ℕ => (2 / ((k : ℝ) + 1)) ^ α) atTop (nhds (0 ^ α)) :=
        h1.rpow_const (Or.inr hα_pos.le)
      rw [Real.zero_rpow hα_pos.ne'] at h2
      simpa using h2.const_mul C
    rw [Metric.tendsto_atTop] at hzero
    obtain ⟨N, hN⟩ := hzero ε hε
    refine ⟨N, fun m hm k hk => ?_⟩
    rw [Real.dist_eq]
    have h1 := hE_holder (e x m) (he x m hxU).1 (e x k) (he x k hxU).1
    have hdist : ‖e x m - e x k‖ ≤ 2 / ((N : ℝ) + 1) := by
      have hdm : dist (e x m) x < 1 / ((m : ℝ) + 1) := (he x m hxU).2
      have hdk : dist (e x k) x < 1 / ((k : ℝ) + 1) := (he x k hxU).2
      have hm_le : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      have hk_le : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      have htri := dist_triangle_right (e x m) (e x k) x
      rw [dist_eq_norm] at htri
      have hadd : 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) = 2 / ((N : ℝ) + 1) := by ring
      linarith
    have hrpow : ‖e x m - e x k‖ ^ α ≤ (2 / ((N : ℝ) + 1)) ^ α :=
      Real.rpow_le_rpow (norm_nonneg _) hdist hα_pos.le
    have hNlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg hC_nonneg (Real.rpow_nonneg (by positivity) _))] at hNlt
    calc |u (e x m) - u (e x k)| ≤ C * ‖e x m - e x k‖ ^ α := h1
      _ ≤ C * (2 / ((N : ℝ) + 1)) ^ α := mul_le_mul_of_nonneg_left hrpow hC_nonneg
      _ < ε := hNlt
  have hv_ex : ∀ x : EuclideanSpace ℝ (Fin n), ∃ L : ℝ,
      x ∈ U → Tendsto (fun k => u (e x k)) atTop (nhds L) := by
    intro x
    by_cases hxU : x ∈ U
    · obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hu_cauchy x hxU)
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h => absurd h hxU⟩
  choose v hv using hv_ex
  refine ⟨v, ⟨M, ?_⟩, ⟨C, ?_⟩, ?_⟩
  · intro x hxU
    have hlim : Tendsto (fun k => |u (e x k)|) atTop (nhds |v x|) := (hv x hxU).abs
    exact le_of_tendsto hlim (Eventually.of_forall fun k => (he x k hxU).1.2.1)
  · intro x hxU y hyU
    have hlimL : Tendsto (fun k => |u (e x k) - u (e y k)|) atTop (nhds |v x - v y|) :=
      ((hv x hxU).sub (hv y hyU)).abs
    have hlimR : Tendsto (fun k => C * ‖e x k - e y k‖ ^ α) atTop (nhds (C * ‖x - y‖ ^ α)) := by
      have h1 : Tendsto (fun k => ‖e x k - e y k‖) atTop (nhds ‖x - y‖) :=
        ((he_tend x hxU).sub (he_tend y hyU)).norm
      exact (h1.rpow_const (Or.inr hα_pos.le)).const_mul C
    exact le_of_tendsto_of_tendsto hlimL hlimR
      (Eventually.of_forall fun k => hE_holder (e x k) (he x k hxU).1 (e y k) (he y k hyU).1)
  · refine hE_ae.mono fun x hxE => ?_
    have hxU : x ∈ U := hxE.1
    have hlim_u : Tendsto (fun k => u (e x k)) atTop (nhds (u x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hzero : Tendsto (fun k : ℕ => C * ‖x - e x k‖ ^ α) atTop (nhds 0) := by
        have h1 : Tendsto (fun k => ‖x - e x k‖) atTop (nhds ‖x - x‖) :=
          (tendsto_const_nhds.sub (he_tend x hxU)).norm
        have h2 : Tendsto (fun k => ‖x - e x k‖ ^ α) atTop (nhds (‖x - x‖ ^ α)) :=
          h1.rpow_const (Or.inr hα_pos.le)
        rw [sub_self, norm_zero, Real.zero_rpow hα_pos.ne'] at h2
        simpa using h2.const_mul C
      rw [Metric.tendsto_atTop] at hzero
      obtain ⟨N, hN⟩ := hzero ε hε
      refine ⟨N, fun k hk => ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      have hle := hE_holder x hxE (e x k) (he x k hxU).1
      have hlt := hN k hk
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg hC_nonneg (Real.rpow_nonneg (norm_nonneg _) _))] at hlt
      exact lt_of_le_of_lt hle hlt
    exact tendsto_nhds_unique hlim_u (hv x hxU)
