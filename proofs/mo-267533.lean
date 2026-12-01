import OMAStatements.S_mo_267533

open OMA.S_mo_267533 Set Filter Topology

private noncomputable def counterF (r : Parameter) (p : ℝ × ℝ) : ℝ :=
  if r.1 = 0 then p.2 else p.2 - (1 / r.1) * p.2 ^ 2 - p.1

private lemma counterF_good (r : Parameter) :
    ContDiff ℝ 1 (counterF r) ∧ counterF r (0, 0) = 0 ∧ partialY (counterF r) 0 0 = 1 := by
  unfold counterF
  split_ifs with hr
  · refine ⟨contDiff_snd, rfl, ?_⟩
    unfold partialY
    simp
  · refine ⟨?_, by simp, ?_⟩
    · exact (contDiff_snd.sub (contDiff_const.mul (contDiff_snd.pow 2))).sub contDiff_fst
    · unfold partialY
      have hd : HasDerivAt (fun z : ℝ => z - 1 / r.1 * z ^ 2 - 0)
          (1 - 1 / r.1 * (2 * (0 : ℝ) ^ 1) - 0) 0 := by
        exact ((hasDerivAt_id 0).sub ((hasDerivAt_pow 2 0).const_mul (1 / r.1))).sub
          (hasDerivAt_const 0 0)
      rw [hd.deriv]
      ring

private lemma not_commonDomains_counterF : ¬ CommonDomains counterF := by
  rintro ⟨U, V, hUopen, _, h0U, _, hsol⟩
  obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp hUopen 0 h0U
  let x : ℝ := ρ / 2
  have hx_pos : 0 < x := by positivity
  have hxU : x ∈ U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    dsimp only [x]
    linarith
  let rval : ℝ := min 1 (2 * x)
  have hr_pos : 0 < rval := lt_min zero_lt_one (by linarith)
  have hr_mem : rval ∈ Icc (0 : ℝ) 1 := ⟨hr_pos.le, min_le_left _ _⟩
  let r : Parameter := ⟨rval, hr_mem⟩
  obtain ⟨f, _, _, _, hf_eq⟩ := hsol r
  have hzero := hf_eq x hxU
  unfold counterF at hzero
  rw [if_neg hr_pos.ne'] at hzero
  have hsq : 0 ≤ (1 / rval) * (f x - rval / 2) ^ 2 := by positivity
  have hle : f x - (1 / rval) * (f x) ^ 2 ≤ rval / 4 := by
    have hident : rval / 4 - (f x - (1 / rval) * (f x) ^ 2) =
        (1 / rval) * (f x - rval / 2) ^ 2 := by
      field_simp [hr_pos.ne']
      ring
    linarith
  have hr_le : rval ≤ 2 * x := min_le_right _ _
  linarith

private lemma positive_commonDomains
    (F : Parameter → ℝ × ℝ → ℝ) (ε δ m : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hm : 0 < m)
    (hF : ∀ r, ContDiff ℝ 1 (F r) ∧ F r (0, 0) = 0)
    (hhor : ∀ r x, |x| < ε → |F r (x, 0)| < m * δ)
    (hvert : ∀ r x y, |x| < ε → |y| ≤ δ → m ≤ partialY (F r) x y) :
    CommonDomains F := by
  refine ⟨Ioo (-ε) ε, Ioo (-δ) δ, isOpen_Ioo, isOpen_Ioo,
    ⟨by linarith, hε⟩, ⟨by linarith, hδ⟩, fun r => ?_⟩
  obtain ⟨hFr_cd, hFr0⟩ := hF r
  have hFr_cont : Continuous (F r) := hFr_cd.continuous
  have hFr_diff : ∀ p, DifferentiableAt ℝ (F r) p :=
    fun p => (hFr_cd.differentiable (by simp)).differentiableAt
  have hy_hasDeriv : ∀ x y, HasDerivAt (fun z => F r (x, z)) (partialY (F r) x y) y := by
    intro x y
    have hcomp : DifferentiableAt ℝ (fun z : ℝ => F r (x, z)) y :=
      (hFr_diff (x, y)).comp y (differentiableAt_const x |>.prodMk differentiableAt_id)
    exact hcomp.hasDerivAt
  have hy_mono_gap : ∀ x, |x| < ε → ∀ y₁ y₂, -δ ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ δ →
      m * (y₂ - y₁) ≤ F r (x, y₂) - F r (x, y₁) := by
    intro x hx y₁ y₂ hy₁ h12 hy₂
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun z => F r (x, z)) (Icc y₁ y₂) :=
        (hFr_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
      have hdiff : DifferentiableOn ℝ (fun z => F r (x, z)) (Ioo y₁ y₂) :=
        fun z _ => (hy_hasDeriv x z).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope (fun z => F r (x, z)) hlt hcont hdiff
      have hc_abs : |c| ≤ δ := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
      have hge : m ≤ deriv (fun z => F r (x, z)) c := hvert r x c hx hc_abs
      rw [hmv] at hge
      have hpos : 0 < y₂ - y₁ := sub_pos.mpr hlt
      exact (le_div_iff₀ hpos).mp hge
  have hy_strictMono : ∀ x, |x| < ε → StrictMonoOn (fun z => F r (x, z)) (Icc (-δ) δ) := by
    intro x hx y₁ hy₁ y₂ hy₂ hlt
    have hgap := hy_mono_gap x hx y₁ y₂ hy₁.1 hlt.le hy₂.2
    have hpos : 0 < m * (y₂ - y₁) := mul_pos hm (sub_pos.mpr hlt)
    linarith
  have hex_root : ∀ x ∈ Ioo (-ε) ε, ∃ y ∈ Ioo (-δ) δ, F r (x, y) = 0 := by
    intro x hx
    have hx_abs : |x| < ε := abs_lt.mpr hx
    have h0_abs : |F r (x, 0)| < m * δ := hhor r x hx_abs
    have hpos_top : 0 < F r (x, δ) := by
      have h1 := hy_mono_gap x hx_abs 0 δ (by linarith) hδ.le le_rfl
      have h2 := (abs_lt.mp h0_abs).1
      linarith
    have hneg_bot : F r (x, -δ) < 0 := by
      have h1 := hy_mono_gap x hx_abs (-δ) 0 le_rfl (by linarith) hδ.le
      have h2 := (abs_lt.mp h0_abs).2
      linarith
    have hcont : ContinuousOn (fun z => F r (x, z)) (Icc (-δ) δ) :=
      (hFr_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    have h0_mem : (0 : ℝ) ∈ Icc (F r (x, -δ)) (F r (x, δ)) := ⟨hneg_bot.le, hpos_top.le⟩
    obtain ⟨y, hy_icc, hy_eq⟩ := intermediate_value_Icc (by linarith : -δ ≤ δ) hcont h0_mem
    refine ⟨y, ⟨?_, ?_⟩, hy_eq⟩
    · by_contra hle
      have heq : y = -δ := le_antisymm (not_lt.mp hle) hy_icc.1
      rw [heq] at hy_eq; linarith
    · by_contra hle
      have heq : y = δ := le_antisymm hy_icc.2 (not_lt.mp hle)
      rw [heq] at hy_eq; linarith
  classical
  let f : ℝ → ℝ := fun x =>
    if hx : x ∈ Ioo (-ε) ε then Classical.choose (hex_root x hx) else 0
  have hf_mem : ∀ x ∈ Ioo (-ε) ε, f x ∈ Ioo (-δ) δ := by
    intro x hx
    simp only [f, dif_pos hx]
    exact (Classical.choose_spec (hex_root x hx)).1
  have hf_eq : ∀ x ∈ Ioo (-ε) ε, F r (x, f x) = 0 := by
    intro x hx
    simp only [f, dif_pos hx]
    exact (Classical.choose_spec (hex_root x hx)).2
  have hf_zero : f 0 = 0 := by
    have h0U : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
    have hf0_icc : f 0 ∈ Icc (-δ) δ := ⟨(hf_mem 0 h0U).1.le, (hf_mem 0 h0U).2.le⟩
    have h0_icc : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
    exact (hy_strictMono 0 (by simpa using hε)).injOn hf0_icc h0_icc
      ((hf_eq 0 h0U).trans hFr0.symm)
  have hf_contOn : ContinuousOn f (Ioo (-ε) ε) := by
    intro x₀ hx₀
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    have hy₀ : f x₀ ∈ Ioo (-δ) δ := hf_mem x₀ hx₀
    let η' : ℝ := min (η / 2) (min (δ - f x₀) (f x₀ - (-δ)) / 2)
    have hη'_pos : 0 < η' := by
      refine lt_min (by positivity) ?_
      have h1 : 0 < δ - f x₀ := sub_pos.mpr hy₀.2
      have h2 : 0 < f x₀ - (-δ) := by linarith [hy₀.1]
      have : 0 < min (δ - f x₀) (f x₀ - (-δ)) := lt_min h1 h2
      linarith
    have hη'_le : η' < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hy_lo_mem : f x₀ - η' ∈ Icc (-δ) δ := by
      have h1 : η' ≤ (f x₀ - (-δ)) / 2 :=
        (min_le_right _ _).trans (by linarith [min_le_right (δ - f x₀) (f x₀ - (-δ))])
      exact ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩
    have hy_hi_mem : f x₀ + η' ∈ Icc (-δ) δ := by
      have h1 : η' ≤ (δ - f x₀) / 2 :=
        (min_le_right _ _).trans (by linarith [min_le_left (δ - f x₀) (f x₀ - (-δ))])
      exact ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩
    have hfx₀_icc : f x₀ ∈ Icc (-δ) δ := ⟨hy₀.1.le, hy₀.2.le⟩
    have hlo_neg : F r (x₀, f x₀ - η') < 0 := by
      rw [← hf_eq x₀ hx₀]
      exact hy_strictMono x₀ (abs_lt.mpr hx₀) hy_lo_mem hfx₀_icc (by linarith)
    have hhi_pos : 0 < F r (x₀, f x₀ + η') := by
      rw [← hf_eq x₀ hx₀]
      exact hy_strictMono x₀ (abs_lt.mpr hx₀) hfx₀_icc hy_hi_mem (by linarith)
    have hcont_lo : Continuous (fun x => F r (x, f x₀ - η')) :=
      hFr_cont.comp (continuous_id.prodMk continuous_const)
    have hcont_hi : Continuous (fun x => F r (x, f x₀ + η')) :=
      hFr_cont.comp (continuous_id.prodMk continuous_const)
    have hopen_lo : IsOpen {x | F r (x, f x₀ - η') < 0} := isOpen_lt hcont_lo continuous_const
    have hopen_hi : IsOpen {x | 0 < F r (x, f x₀ + η')} := isOpen_lt continuous_const hcont_hi
    obtain ⟨ρ, hρ_pos, hball⟩ :=
      Metric.isOpen_iff.mp (hopen_lo.inter hopen_hi) x₀ ⟨hlo_neg, hhi_pos⟩
    refine ⟨ρ, hρ_pos, fun x hxU hdist => ?_⟩
    obtain ⟨hneg_x, hpos_x⟩ := hball hdist
    have hfx_icc : f x ∈ Icc (-δ) δ := ⟨(hf_mem x hxU).1.le, (hf_mem x hxU).2.le⟩
    have hmono := hy_strictMono x (abs_lt.mpr hxU)
    have hgt : f x₀ - η' < f x := by
      by_contra hle
      have := hmono.monotoneOn hfx_icc hy_lo_mem (not_lt.mp hle)
      rw [hf_eq x hxU] at this
      exact not_le_of_gt hneg_x this
    have hlt : f x < f x₀ + η' := by
      by_contra hle
      have := hmono.monotoneOn hy_hi_mem hfx_icc (not_lt.mp hle)
      rw [hf_eq x hxU] at this
      exact not_le_of_gt hpos_x this
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  let gDeriv : ℝ → ℝ := fun x =>
    -(fderiv ℝ (F r) (x, f x) (1, 0)) / (fderiv ℝ (F r) (x, f x) (0, 1))
  have hpy_eq : ∀ x y, fderiv ℝ (F r) (x, y) (0, 1) = partialY (F r) x y := by
    intro x y
    have hf1 := (hFr_diff (x, y)).hasFDerivAt
    have hcomp : HasDerivAt (fun z : ℝ => F r (x, z))
        (fderiv ℝ (F r) (x, y) (0, 1)) y := by
      have hpair : HasDerivAt (fun z : ℝ => (x, z)) (0, 1) y :=
        (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
      exact hf1.comp_hasDerivAt y hpair
    exact hcomp.deriv.symm
  have hf_hasDerivAt : ∀ x₀ ∈ Ioo (-ε) ε, HasDerivAt f (gDeriv x₀) x₀ := by
    intro x₀ hx₀
    have hy₀ : f x₀ ∈ Ioo (-δ) δ := hf_mem x₀ hx₀
    let L := fderiv ℝ (F r) (x₀, f x₀)
    let px : ℝ := L (1, 0)
    let py : ℝ := L (0, 1)
    have hpy_ge : m ≤ py := by
      show m ≤ fderiv ℝ (F r) (x₀, f x₀) (0, 1)
      rw [hpy_eq x₀ (f x₀)]
      exact hvert r x₀ (f x₀) (abs_lt.mpr hx₀) (abs_le.mpr ⟨hy₀.1.le, hy₀.2.le⟩)
    have hpy_pos : 0 < py := lt_of_lt_of_le hm hpy_ge
    have hL_eval : ∀ a b : ℝ, L (a, b) = px * a + py * b := by
      intro a b
      have hdecomp : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hF_fderiv : HasFDerivAt (F r) L (x₀, f x₀) := (hFr_diff (x₀, f x₀)).hasFDerivAt
    have hcontAt : ContinuousAt f x₀ := hf_contOn.continuousAt (isOpen_Ioo.mem_nhds hx₀)
    have htend_pair : Tendsto (fun x => (x, f x)) (𝓝 x₀) (𝓝 (x₀, f x₀)) :=
      continuousAt_id.prodMk hcontAt
    have hlittleo : (fun x => F r (x, f x) - F r (x₀, f x₀) - L ((x, f x) - (x₀, f x₀))) =o[𝓝 x₀]
        (fun x => (x, f x) - (x₀, f x₀)) :=
      hF_fderiv.isLittleO.comp_tendsto htend_pair
    have hev_eq : ∀ᶠ x in 𝓝 x₀,
        F r (x, f x) - F r (x₀, f x₀) - L ((x, f x) - (x₀, f x₀)) =
          -(px * (x - x₀) + py * (f x - f x₀)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx₀] with x hx
      rw [hf_eq x hx, hf_eq x₀ hx₀, sub_self, zero_sub]
      change -(L (x - x₀, f x - f x₀)) = _
      rw [hL_eval]
    have hbound_fx : ∀ᶠ x in 𝓝 x₀, |f x - f x₀| ≤ (2 * (|px| + m / 2) / m) * |x - x₀| := by
      have hbound := hlittleo.bound (show (0 : ℝ) < m / 2 by positivity)
      filter_upwards [hbound, hev_eq] with x hx hxeq
      rw [hxeq, Real.norm_eq_abs, abs_neg] at hx
      have hnorm : ‖(x, f x) - (x₀, f x₀)‖ ≤ |x - x₀| + |f x - f x₀| := by
        change max ‖x - x₀‖ ‖f x - f x₀‖ ≤ |x - x₀| + |f x - f x₀|
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_le (by linarith [abs_nonneg (f x - f x₀)]) (by linarith [abs_nonneg (x - x₀)])
      have h1 : |px * (x - x₀) + py * (f x - f x₀)| ≤ (m / 2) * (|x - x₀| + |f x - f x₀|) :=
        le_trans hx (mul_le_mul_of_nonneg_left hnorm (by positivity))
      have htri : py * |f x - f x₀| - |px| * |x - x₀| ≤ |px * (x - x₀) + py * (f x - f x₀)| := by
        have hpy_abs : py * |f x - f x₀| = |py * (f x - f x₀)| := by
          rw [abs_mul, abs_of_pos hpy_pos]
        have hpx_abs : |px| * |x - x₀| = |px * (x - x₀)| := (abs_mul _ _).symm
        rw [hpy_abs, hpx_abs]
        have := abs_sub_abs_le_abs_sub (py * (f x - f x₀)) (-(px * (x - x₀)))
        rw [abs_neg, sub_neg_eq_add, add_comm] at this
        exact this
      have h2 : (m / 2) * |f x - f x₀| ≤ (|px| + m / 2) * |x - x₀| := by
        have : m * |f x - f x₀| ≤ py * |f x - f x₀| :=
          mul_le_mul_of_nonneg_right hpy_ge (abs_nonneg _)
        linarith
      have h3 : |f x - f x₀| ≤ (2 * (|px| + m / 2) / m) * |x - x₀| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm]
        linarith
      exact h3
    rw [hasDerivAt_iff_isLittleO]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    let K : ℝ := 1 + 2 * (|px| + m / 2) / m
    have hK_pos : 0 < K := by
      have : 0 ≤ 2 * (|px| + m / 2) / m := by positivity
      linarith
    have hc'_pos : 0 < c * py / K := by positivity
    have hbound := hlittleo.bound hc'_pos
    filter_upwards [hbound, hev_eq, hbound_fx] with x hx hxeq hfx
    rw [hxeq, Real.norm_eq_abs, abs_neg] at hx
    have hnorm : ‖(x, f x) - (x₀, f x₀)‖ ≤ K * |x - x₀| := by
      have hmax : ‖(x, f x) - (x₀, f x₀)‖ ≤ |x - x₀| + |f x - f x₀| := by
        change max ‖x - x₀‖ ‖f x - f x₀‖ ≤ |x - x₀| + |f x - f x₀|
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_le (by linarith [abs_nonneg (f x - f x₀)]) (by linarith [abs_nonneg (x - x₀)])
      calc ‖(x, f x) - (x₀, f x₀)‖
          ≤ |x - x₀| + |f x - f x₀| := hmax
        _ ≤ |x - x₀| + (2 * (|px| + m / 2) / m) * |x - x₀| := by linarith
        _ = K * |x - x₀| := by dsimp only [K]; ring
    have hrem : |px * (x - x₀) + py * (f x - f x₀)| ≤ (c * py) * |x - x₀| := by
      calc |px * (x - x₀) + py * (f x - f x₀)|
          ≤ (c * py / K) * ‖(x, f x) - (x₀, f x₀)‖ := hx
        _ ≤ (c * py / K) * (K * |x - x₀|) := mul_le_mul_of_nonneg_left hnorm hc'_pos.le
        _ = (c * py) * |x - x₀| := by field_simp [hK_pos.ne']
    have hdiff : f x - f x₀ - (x - x₀) • gDeriv x₀ =
        (px * (x - x₀) + py * (f x - f x₀)) / py := by
      have hpy_ne : py ≠ 0 := hpy_pos.ne'
      change f x - f x₀ - (x - x₀) * (-px / py) = (px * (x - x₀) + py * (f x - f x₀)) / py
      field_simp [hpy_ne]
      ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff, abs_div, abs_of_pos hpy_pos,
      div_le_iff₀ hpy_pos]
    linarith
  have hg_contOn : ContinuousOn gDeriv (Ioo (-ε) ε) := by
    have hfderiv_cont : Continuous (fderiv ℝ (F r)) := hFr_cd.continuous_fderiv (by simp)
    have hpair_cont : ContinuousOn (fun x => (x, f x)) (Ioo (-ε) ε) :=
      continuousOn_id.prodMk hf_contOn
    have hcomp_cont : ContinuousOn (fun x => fderiv ℝ (F r) (x, f x)) (Ioo (-ε) ε) :=
      hfderiv_cont.comp_continuousOn hpair_cont
    have hpx_cont : ContinuousOn (fun x => fderiv ℝ (F r) (x, f x) (1, 0)) (Ioo (-ε) ε) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn hcomp_cont
    have hpy_cont : ContinuousOn (fun x => fderiv ℝ (F r) (x, f x) (0, 1)) (Ioo (-ε) ε) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn hcomp_cont
    refine hpx_cont.neg.div hpy_cont fun x hx => ?_
    rw [hpy_eq x (f x)]
    have hy := hf_mem x hx
    have hge := hvert r x (f x) (abs_lt.mpr hx) (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
    linarith
  have hf_cd : ContDiffOn ℝ 1 f (Ioo (-ε) ε) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl,
      contDiffOn_succ_iff_derivWithin (isOpen_Ioo.uniqueDiffOn)]
    refine ⟨fun x hx => (hf_hasDerivAt x hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    change ContDiffOn ℝ 0 (derivWithin f (Ioo (-ε) ε)) (Ioo (-ε) ε)
    rw [contDiffOn_zero]
    refine hg_contOn.congr fun x hx => ?_
    rw [derivWithin_of_isOpen isOpen_Ioo hx, (hf_hasDerivAt x hx).deriv]
  exact ⟨f, hf_cd, hf_mem, hf_zero, hf_eq⟩

theorem OMA.solution : type_of% @OMA.S_mo_267533.main :=
  ⟨⟨counterF, counterF_good, not_commonDomains_counterF⟩, positive_commonDomains⟩
