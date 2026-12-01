import OMAStatements.S_mo_401707

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_401707.main := by
  intro hall
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => ‖x‖ ^ 2 - 1
  let W : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 \
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)
  have hpre0 : φ ⁻¹' ({0} : Set ℝ) = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_sphere, dist_zero_right, φ]
    constructor
    · intro h
      have hsq : ‖x‖ ^ 2 = 1 := by linarith
      nlinarith [norm_nonneg x]
    · intro h
      rw [h]; norm_num
  have hne0 : (φ ⁻¹' ({0} : Set ℝ)).Nonempty := by
    rw [hpre0]
    refine ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), ?_⟩
    simp [Metric.mem_sphere]
  have hW_compact : IsCompact W :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).diff Metric.isOpen_ball
  have hpre0_int : φ ⁻¹' ({0} : Set ℝ) ⊆ interior W := by
    let U : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)
    have hUopen : IsOpen U := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
    have hUW : U ⊆ W := by
      intro x hx
      refine ⟨Metric.ball_subset_closedBall hx.1, fun hb => hx.2 (Metric.ball_subset_closedBall hb)⟩
    have hsubU : φ ⁻¹' ({0} : Set ℝ) ⊆ U := by
      rw [hpre0]
      intro x hx
      rw [Metric.mem_sphere, dist_zero_right] at hx
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, hx]; norm_num
      · rw [Metric.mem_closedBall, dist_zero_right, hx]; norm_num
    exact hsubU.trans (interior_maximal hUW hUopen)
  have hφ_contDiff : ContDiff ℝ 1 φ :=
    (contDiff_norm_sq ℝ).sub contDiff_const
  have hφ_fderiv : ∀ x ∈ W, fderiv ℝ φ x ≠ 0 := by
    intro x hx hzero
    have hx_ge : (1 / 2 : ℝ) ≤ ‖x‖ := by
      have hnb := hx.2
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hnb
      exact hnb
    have hd : HasFDerivAt φ ((2 : ℝ) • (innerSL ℝ x)) x := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have hsimp : (fun h : EuclideanSpace ℝ (Fin 2) =>
          φ (x + h) - φ x - ((2 : ℝ) • innerSL ℝ x) h) = (fun h => ‖h‖ ^ 2) := by
        ext h
        simp only [φ, ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul]
        rw [norm_add_sq_real]
        ring
      rw [hsimp]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      rw [Metric.eventually_nhds_iff]
      refine ⟨c, hc, fun h hh => ?_⟩
      rw [dist_zero_right] at hh
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
    have hfd : fderiv ℝ φ x = (2 : ℝ) • (innerSL ℝ x) := hd.fderiv
    rw [hzero] at hfd
    have hval := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L x) hfd
    simp only [ContinuousLinearMap.zero_apply, ContinuousLinearMap.smul_apply,
      innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul] at hval
    nlinarith
  have hsmall : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, |t| < t₀ → φ ⁻¹' {t} ⊆ W := by
    refine ⟨1 / 2, by norm_num, fun t ht x hx => ?_⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, φ] at hx
    have hsq : ‖x‖ ^ 2 = 1 + t := by linarith
    have habs := abs_lt.mp ht
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      nlinarith [norm_nonneg x]
    · rw [Metric.mem_ball, dist_zero_right, not_lt]
      nlinarith [norm_nonneg x]
  let S : Set (EuclideanSpace ℝ (Fin 2)) := φ ⁻¹' ({0} : Set ℝ)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := Set.indicator S (fun _ => (1 : ℝ))
  have hf_int : Integrable f := by
    have hvol : volume S = 0 := by
      change volume (φ ⁻¹' {0}) = 0
      rw [hpre0]
      exact Measure.addHaar_sphere volume (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)
    have hae : f =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin 2) → ℝ) := by
      filter_upwards [compl_mem_ae_iff.mpr hvol] with x hx
      exact Set.indicator_of_notMem hx _
    exact (integrable_zero _ _ _).congr hae.symm
  have htend := hall φ W hne0 hW_compact hpre0_int hφ_contDiff.contDiffOn hφ_fderiv hsmall f hf_int
  have hzero_on : ∀ t : ℝ, t ≠ 0 → (∫ x in φ ⁻¹' {t}, f x ∂(μH[1])) = 0 := by
    intro t ht
    have hdisj : Disjoint (φ ⁻¹' {t}) S := by
      rw [Set.disjoint_left]
      intro x hxt hx0
      exact ht (hxt.symm.trans hx0)
    have hfg : Set.EqOn f (fun _ => (0 : ℝ)) (φ ⁻¹' {t}) := fun x hx =>
      Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hx) _
    rw [setIntegral_congr_fun (measurableSet_singleton t |>.preimage hφ_contDiff.continuous.measurable) hfg]
    simp
  have htend0 : Tendsto (fun t : ℝ => ∫ x in φ ⁻¹' {t}, f x ∂(μH[1])) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hzero_on t ht).symm
  have heq0 : (∫ x in S, f x ∂(μH[1])) = 0 := tendsto_nhds_unique htend htend0
  have hint_eq : (∫ x in S, f x ∂(μH[1])) = (μH[1] S).toReal := by
    have hfg : Set.EqOn f (fun _ => (1 : ℝ)) S := fun x hx => Set.indicator_of_mem hx _
    have hSmeas : MeasurableSet S := by
      change MeasurableSet (φ ⁻¹' {0})
      rw [hpre0]; exact Metric.isClosed_sphere.measurableSet
    rw [setIntegral_congr_fun hSmeas hfg, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real]
  -- Show 0 < μH[1] S < ⊤
  have hpos : (2 : ℝ≥0∞) ≤ μH[1] S := by
    let proj : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => x 0
    have hlip : LipschitzWith 1 proj := by
      intro x y
      simp only [ENNReal.coe_one, one_mul, edist_dist]
      exact ENNReal.ofReal_le_ofReal (by
        have := PiLp.norm_apply_le (x - y) (0 : Fin 2)
        simpa [proj, dist_eq_norm, Real.norm_eq_abs] using this)
    have himg : Set.Icc (-1 : ℝ) 1 ⊆ proj '' S := by
      intro u hu
      have h1 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      let x : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u, Real.sqrt (1 - u ^ 2)]
      refine ⟨x, ?_, rfl⟩
      change x ∈ φ ⁻¹' {0}
      rw [hpre0, Metric.mem_sphere, dist_zero_right]
      have hsq : ‖x‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        change u ^ 2 + (Real.sqrt (1 - u ^ 2)) ^ 2 = 1
        rw [Real.sq_sqrt h1]
        ring
      nlinarith [norm_nonneg x]
    calc (2 : ℝ≥0∞) = ENNReal.ofReal (1 - (-1 : ℝ)) := by norm_num
      _ = volume (Set.Icc (-1 : ℝ) 1) := Real.volume_Icc.symm
      _ = μH[1] (Set.Icc (-1 : ℝ) 1) := by rw [MeasureTheory.hausdorffMeasure_real]
      _ ≤ μH[1] (proj '' S) := measure_mono himg
      _ ≤ ((1 : NNReal) : ℝ≥0∞) ^ (1 : ℝ) * μH[1] S := hlip.hausdorffMeasure_image_le zero_le_one S
      _ = μH[1] S := by simp
  have hfin : μH[1] S < ⊤ := by
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ =>
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos θ, Real.sin θ]
    have hlip : LipschitzWith 2 γ := by
      intro a b
      rw [edist_dist, edist_dist]
      have hdist : dist (γ a) (γ b) ≤ 2 * dist a b := by
        have hsq : dist (γ a) (γ b) ^ 2 ≤ (2 * dist a b) ^ 2 := by
          rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          change (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 ≤ (2 * dist a b) ^ 2
          have hc : |Real.cos a - Real.cos b| ≤ dist a b := Real.lipschitzWith_cos.dist_le_mul a b |>.trans (by simp)
          have hs : |Real.sin a - Real.sin b| ≤ dist a b := Real.lipschitzWith_sin.dist_le_mul a b |>.trans (by simp)
          have hc2 : (Real.cos a - Real.cos b) ^ 2 ≤ dist a b ^ 2 := by
            nlinarith [sq_abs (Real.cos a - Real.cos b), abs_nonneg (Real.cos a - Real.cos b), dist_nonneg (x := a) (y := b)]
          have hs2 : (Real.sin a - Real.sin b) ^ 2 ≤ dist a b ^ 2 := by
            nlinarith [sq_abs (Real.sin a - Real.sin b), abs_nonneg (Real.sin a - Real.sin b), dist_nonneg (x := a) (y := b)]
          nlinarith
        nlinarith [dist_nonneg (x := γ a) (y := γ b), dist_nonneg (x := a) (y := b)]
      calc ENNReal.ofReal (dist (γ a) (γ b))
          ≤ ENNReal.ofReal (2 * dist a b) := ENNReal.ofReal_le_ofReal hdist
        _ = ((2 : NNReal) : ℝ≥0∞) * ENNReal.ofReal (dist a b) := by
            rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
    have hcov : S ⊆ γ '' Set.Icc (-Real.pi) Real.pi := by
      intro x hx
      change x ∈ φ ⁻¹' {0} at hx
      rw [hpre0, Metric.mem_sphere, dist_zero_right] at hx
      let z : ℂ := ⟨x 0, x 1⟩
      have hz : ‖z‖ = 1 := by
        have hsq : ‖x‖ ^ 2 = 1 := by rw [hx]; norm_num
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hsq
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only [z, ← sq]
        rw [hsq, Real.sqrt_one]
      refine ⟨z.arg, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
      ext i
      fin_cases i
      · change Real.cos z.arg = x 0
        rw [Complex.cos_arg (by intro h0; rw [h0, norm_zero] at hz; norm_num at hz), hz, div_one]
      · change Real.sin z.arg = x 1
        rw [Complex.sin_arg, hz, div_one]
    calc μH[1] S ≤ μH[1] (γ '' Set.Icc (-Real.pi) Real.pi) := measure_mono hcov
      _ ≤ ((2 : NNReal) : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (Set.Icc (-Real.pi) Real.pi) :=
          hlip.hausdorffMeasure_image_le zero_le_one _
      _ = (2 : ℝ≥0∞) * volume (Set.Icc (-Real.pi) Real.pi) := by
          rw [MeasureTheory.hausdorffMeasure_real]
          norm_num
      _ = (2 : ℝ≥0∞) * ENNReal.ofReal (Real.pi - -Real.pi) := by rw [Real.volume_Icc]
      _ < ⊤ := ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
  rw [hint_eq] at heq0
  have hge2 : (2 : ℝ) ≤ (μH[1] S).toReal := by
    have := ENNReal.toReal_mono hfin.ne hpos
    simpa using this
  linarith
