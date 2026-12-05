import OMAStatements.S_mo_449875

open MeasureTheory Set Filter

namespace OMA_mo_449875

lemma integral_exp_neg_Ioi_zero :
    ∫ x in Ioi (0 : ℝ), Real.exp (-x) ∂volume = 1 := by
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-x)) x := by
    intro x _
    simpa using ((hasDerivAt_neg x).exp.fun_neg)
  have ht : Tendsto (fun t => -Real.exp (-t)) atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.neg)
  have h1 := integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrableOn_exp_neg_Ioi 0) ht
  simpa using h1

end OMA_mo_449875

theorem OMA.solution : type_of% @OMA.S_mo_449875.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    unfold OMA.S_mo_449875.p
    positivity
  · have h_ioi : ∫ x in Ioi (0 : ℝ), OMA.S_mo_449875.p x ∂volume = 1 / 2 := by
      have hcongr : EqOn OMA.S_mo_449875.p (fun x => (1 / 2 : ℝ) * Real.exp (-x)) (Ioi 0) := by
        intro x hx
        simp only [OMA.S_mo_449875.p, abs_of_pos (mem_Ioi.mp hx)]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        OMA_mo_449875.integral_exp_neg_Ioi_zero, mul_one]
    have heven : ∀ x : ℝ, OMA.S_mo_449875.p (-x) = OMA.S_mo_449875.p x := fun x => by
      simp [OMA.S_mo_449875.p, abs_neg]
    have hint_ioi : IntegrableOn OMA.S_mo_449875.p (Ioi (0 : ℝ)) := by
      refine IntegrableOn.congr_fun ((integrableOn_exp_neg_Ioi 0).const_mul (1 / 2 : ℝ)) ?_
        measurableSet_Ioi
      intro x hx
      simp [OMA.S_mo_449875.p, abs_of_pos (mem_Ioi.mp hx)]
    have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
      ⟨measurable_neg, Measure.map_neg_eq_self volume⟩
    have hemb : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    have hpre : (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext x; simp
    have h_iio : ∫ x in Iio (0 : ℝ), OMA.S_mo_449875.p x ∂volume = 1 / 2 := by
      have hc : ∫ x in (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ), OMA.S_mo_449875.p (-x) ∂volume =
          ∫ x in Ioi (0 : ℝ), OMA.S_mo_449875.p x ∂volume :=
        hmp.setIntegral_preimage_emb hemb OMA.S_mo_449875.p (Ioi 0)
      rw [hpre] at hc
      simp_rw [heven] at hc
      rw [hc, h_ioi]
    have hint_iio : IntegrableOn OMA.S_mo_449875.p (Iio (0 : ℝ)) := by
      have hi : IntegrableOn (fun x => OMA.S_mo_449875.p (-x)) ((fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ)) :=
        (hmp.integrableOn_comp_preimage hemb).mpr hint_ioi
      rw [hpre] at hi
      simpa [heven] using hi
    have h_iic : ∫ x in Iic (0 : ℝ), OMA.S_mo_449875.p x ∂volume = 1 / 2 := by
      rw [integral_Iic_eq_integral_Iio, h_iio]
    have hint_iic : IntegrableOn OMA.S_mo_449875.p (Iic (0 : ℝ)) := by
      rwa [integrableOn_Iic_iff_integrableOn_Iio]
    have hint_all : Integrable OMA.S_mo_449875.p volume := by
      rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
      exact hint_iic.union hint_ioi
    have hsplit := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hint_all
    rw [show (Iic (0 : ℝ))ᶜ = Ioi 0 from Set.compl_Iic] at hsplit
    rw [← hsplit, h_iic, h_ioi]
    norm_num
  · intro hdiff
    have hd := hdiff.hasDerivAt
    have hd_pos : HasDerivWithinAt OMA.S_mo_449875.p (-(1 / 2 : ℝ)) (Ici 0) 0 := by
      have h0 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.exp (-x)) (-(1 / 2 : ℝ)) 0 := by
        simpa using (((hasDerivAt_neg (0 : ℝ)).exp).const_mul (1 / 2 : ℝ))
      refine h0.hasDerivWithinAt.congr ?_ (by simp [OMA.S_mo_449875.p])
      intro x hx
      simp [OMA.S_mo_449875.p, abs_of_nonneg (mem_Ici.mp hx)]
    have hd_neg : HasDerivWithinAt OMA.S_mo_449875.p (1 / 2 : ℝ) (Iic 0) 0 := by
      have h0 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.exp x) (1 / 2 : ℝ) 0 := by
        simpa using ((Real.hasDerivAt_exp (0 : ℝ)).const_mul (1 / 2 : ℝ))
      refine h0.hasDerivWithinAt.congr ?_ (by simp [OMA.S_mo_449875.p])
      intro x hx
      simp [OMA.S_mo_449875.p, abs_of_nonpos (mem_Iic.mp hx)]
    have h1 := hd_pos.derivWithin (uniqueDiffWithinAt_Ici 0)
    have h1' := hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
    have h2 := hd_neg.derivWithin (uniqueDiffWithinAt_Iic 0)
    have h2' := hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)
    linarith
  · intro φ hφ hsupp
    obtain ⟨R, hRpos, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, R ≤ |x| → φ x = 0 := by
      obtain ⟨r, hr⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
      refine ⟨max r 0 + 1, by linarith [le_max_right r 0], fun x hx => ?_⟩
      by_contra hne
      have hmem : x ∈ Metric.closedBall (0 : ℝ) r := hr (subset_tsupport _ hne)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
      linarith [le_max_left r 0]
    have hφ' : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) φ := hφ
    have hφd : ContDiff ℝ ((0 : ℕ∞) + 1) (deriv φ) := (contDiff_succ_iff_deriv.mp hφ').2.2
    have hφ2d := contDiff_succ_iff_deriv.mp hφd
    have hφ2 : Differentiable ℝ (deriv φ) := hφ2d.1
    have hcont1 : Continuous (deriv φ) := hφ2.continuous
    have hcont2 : Continuous (deriv (deriv φ)) := contDiff_zero.mp hφ2d.2.2
    have hderiv_zero : ∀ x : ℝ, R < |x| → deriv φ x = 0 := by
      intro x hx
      have hev : ∀ᶠ y in nhds x, φ y = 0 := by
        have hlt : R < |x| := hx
        filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_const continuous_abs) hlt] with y hy
        exact hR y hy.le
      exact (Filter.EventuallyEq.deriv_eq hev).trans (by simp)
    have hderiv2_zero : ∀ x : ℝ, R < |x| → deriv (deriv φ) x = 0 := by
      intro x hx
      have hev : ∀ᶠ y in nhds x, deriv φ y = 0 := by
        filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_const continuous_abs) hx] with y hy
        exact hderiv_zero y hy
      exact (Filter.EventuallyEq.deriv_eq hev).trans (by simp)
    let g : ℝ → ℝ := fun x =>
      ((1 / 2 : ℝ) * deriv (deriv φ) x + OMA.S_mo_449875.b x * deriv φ x) *
        OMA.S_mo_449875.p x
    have hg_zero : ∀ x ∉ Ioo (-R - 1) (R + 1), g x = 0 := by
      intro x hx
      have habs : R < |x| := by
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
        rcases hx with h | h <;> rw [lt_abs]
        · right; linarith
        · left; linarith
      simp [g, hderiv_zero x habs, hderiv2_zero x habs]
    let F₁ : ℝ → ℝ := fun t => (1 / 4 : ℝ) * deriv φ t * Real.exp t
    let g₁ : ℝ → ℝ := fun x => (1 / 4 : ℝ) * deriv (deriv φ) x * Real.exp x +
      (1 / 4 : ℝ) * deriv φ x * Real.exp x
    have hF₁_deriv : ∀ x : ℝ, HasDerivAt F₁ (g₁ x) x := fun x => by
      have hd1 : HasDerivAt (deriv φ) (deriv (deriv φ) x) x := (hφ2 x).hasDerivAt
      have hd2 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
      have hprod := (hd1.const_mul (1 / 4 : ℝ)).mul hd2
      rwa [show (1 / 4 : ℝ) * deriv (deriv φ) x * Real.exp x +
          ((1 / 4 : ℝ) * deriv φ x) * Real.exp x = g₁ x by dsimp [g₁]] at hprod
    have hg₁_int : IntervalIntegrable g₁ volume (-R - 1) 0 := by
      have hc : Continuous g₁ :=
        (((continuous_const.mul hcont2).mul Real.continuous_exp).add
          ((continuous_const.mul hcont1).mul Real.continuous_exp))
      exact hc.intervalIntegrable _ _
    have hg_neg_ae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (-R - 1) 0 → g x = g₁ x := by
      have h0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := ae_iff.mpr (by simp [measure_singleton])
      filter_upwards [h0] with x hx0 hmem
      have hle : -R - 1 ≤ 0 := by linarith
      rw [uIoc_of_le hle] at hmem
      have hx_neg : x < 0 := lt_of_le_of_ne hmem.2 hx0
      simp only [g, g₁, OMA.S_mo_449875.b, OMA.S_mo_449875.p, hx_neg, ↓reduceIte, abs_of_neg hx_neg]
      ring
    have hint_neg_eq : ∫ x in (-R - 1)..0, g x = ∫ x in (-R - 1)..0, g₁ x :=
      intervalIntegral.integral_congr_ae hg_neg_ae
    have hg_int_neg_i : IntervalIntegrable g volume (-R - 1) 0 :=
      hg₁_int.congr_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
        (by filter_upwards [hg_neg_ae] with x hx hmem; exact (hx hmem).symm))
    have hval_neg : ∫ x in (-R - 1)..0, g x = (1 / 4 : ℝ) * deriv φ 0 := by
      rw [hint_neg_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF₁_deriv x) hg₁_int]
      have hdz : deriv φ (-R - 1) = 0 := hderiv_zero _ (by rw [abs_of_neg (by linarith)]; linarith)
      simp [F₁, hdz]
    let F₂ : ℝ → ℝ := fun t => (1 / 4 : ℝ) * deriv φ t * Real.exp (-t)
    let g₂ : ℝ → ℝ := fun x => (1 / 4 : ℝ) * deriv (deriv φ) x * Real.exp (-x) -
      (1 / 4 : ℝ) * deriv φ x * Real.exp (-x)
    have hF₂_deriv : ∀ x : ℝ, HasDerivAt F₂ (g₂ x) x := fun x => by
      have hd1 : HasDerivAt (deriv φ) (deriv (deriv φ) x) x := (hφ2 x).hasDerivAt
      have hd2 : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * -1) x := (hasDerivAt_neg x).exp
      have hprod := (hd1.const_mul (1 / 4 : ℝ)).mul hd2
      rwa [show (1 / 4 : ℝ) * deriv (deriv φ) x * Real.exp (-x) +
          ((1 / 4 : ℝ) * deriv φ x) * (Real.exp (-x) * -1) = g₂ x by dsimp [g₂]; ring] at hprod
    have hg₂_int : IntervalIntegrable g₂ volume 0 (R + 1) := by
      have hc : Continuous g₂ :=
        (((continuous_const.mul hcont2).mul (Real.continuous_exp.comp continuous_neg)).sub
          ((continuous_const.mul hcont1).mul (Real.continuous_exp.comp continuous_neg)))
      exact hc.intervalIntegrable _ _
    have hg_pos_ae : ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 (R + 1) → g x = g₂ x := by
      refine ae_of_all _ fun x hmem => ?_
      rw [uIoc_of_le (by linarith : (0 : ℝ) ≤ R + 1)] at hmem
      have hx_pos : 0 < x := hmem.1
      simp only [g, g₂, OMA.S_mo_449875.b, OMA.S_mo_449875.p, not_lt.mpr hx_pos.le, hx_pos.ne',
        ↓reduceIte, abs_of_pos hx_pos]
      ring
    have hint_pos_eq : ∫ x in (0 : ℝ)..(R + 1), g x = ∫ x in (0 : ℝ)..(R + 1), g₂ x :=
      intervalIntegral.integral_congr_ae hg_pos_ae
    have hg_int_pos_i : IntervalIntegrable g volume 0 (R + 1) :=
      hg₂_int.congr_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
        (by filter_upwards [hg_pos_ae] with x hx hmem; exact (hx hmem).symm))
    have hval_pos : ∫ x in (0 : ℝ)..(R + 1), g x = -((1 / 4 : ℝ) * deriv φ 0) := by
      rw [hint_pos_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF₂_deriv x) hg₂_int]
      have hdz : deriv φ (R + 1) = 0 := hderiv_zero _ (by rw [abs_of_pos (by linarith)]; linarith)
      simp [F₂, hdz]
    have htot : ∫ x in (-R - 1)..(R + 1), g x = 0 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hg_int_neg_i hg_int_pos_i,
        hval_neg, hval_pos, add_neg_cancel]
    have hset : ∫ x, g x ∂volume = ∫ x in Ioc (-R - 1) (R + 1), g x ∂volume := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      exact hg_zero x fun hmem => hx ⟨hmem.1, hmem.2.le⟩
    rw [show (∫ x, ((1 / 2 : ℝ) * deriv (deriv φ) x + OMA.S_mo_449875.b x * deriv φ x) *
        OMA.S_mo_449875.p x ∂volume) = ∫ x, g x ∂volume from rfl, hset]
    rw [← intervalIntegral.integral_of_le (by linarith : -R - 1 ≤ R + 1)]
    exact htot
