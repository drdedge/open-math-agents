import OMAStatements.S_arxiv_2602_14019

open MeasureTheory Set Filter in

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_14019.main := by
  intro μ A B C D f hμ0 hμhalf hA hB hC hD hf_cont hf_nonneg hf_bound T hT
  let w : ℝ → ℝ := fun s => f s / (1 + s) ^ (1 / 2 - μ)
  let u : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, w s
  let K : ℝ := A + C * (1 + T) ^ D
  have hK0 : 0 ≤ K := by positivity
  let φ : ℝ → ℝ := fun t => K + B * u t
  let E : ℝ → ℝ := fun t => Real.exp (-(B / (μ + 1 / 2) * (1 + t) ^ (μ + 1 / 2)))
  let H : ℝ → ℝ := fun t => φ t * E t
  have hw_cont : ContinuousOn w (Ici (0 : ℝ)) := by
    refine hf_cont.div ?_ fun x hx => ?_
    · exact (continuousOn_const.add continuousOn_id).rpow_const fun x hx =>
        Or.inl (by dsimp; linarith [mem_Ici.mp hx])
    · exact (Real.rpow_pos_of_pos (by linarith [mem_Ici.mp hx]) _).ne'
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) T) := by
    have hintT : IntervalIntegrable w volume 0 T :=
      (hw_cont.mono (Icc_subset_Ici_self)).intervalIntegrable_of_Icc hT
    simpa [u, Set.uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval' hintT left_mem_uIcc
  have hH_cont : ContinuousOn H (Icc (0 : ℝ) T) := by
    have hE_cont : Continuous E := by
      refine Real.continuous_exp.comp (Continuous.neg (continuous_const.mul ?_))
      exact (continuous_const.add continuous_id).rpow_const fun x => by
        by_cases hx : 1 + x = 0
        · right; linarith
        · left; exact hx
    exact (continuousOn_const.add (continuousOn_const.mul hu_cont)).mul hE_cont.continuousOn
  have hH_deriv : ∀ t ∈ Ioo (0 : ℝ) T, ∃ H' : ℝ, HasDerivAt H H' t ∧ H' ≤ 0 := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have h1t_pos : 0 < 1 + t := by linarith
    have hint_t : IntervalIntegrable w volume 0 t :=
      (hw_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht0.le
    have hmeas : StronglyMeasurableAtFilter w (nhds t) volume :=
      (hw_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht0
    have hu_deriv : HasDerivAt u (w t) t :=
      intervalIntegral.integral_hasDerivAt_right hint_t hmeas (hw_cont.continuousAt (Ici_mem_nhds ht0))
    have hφ_deriv : HasDerivAt φ (B * w t) t :=
      (hu_deriv.const_mul B).const_add K
    have hrpow_deriv : HasDerivAt (fun x : ℝ => (1 + x) ^ (μ + 1 / 2))
        ((μ + 1 / 2) * (1 + t) ^ (μ + 1 / 2 - 1)) t := by
      have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
        simpa using (hasDerivAt_id t).const_add 1
      simpa using hlin.rpow_const (Or.inl h1t_pos.ne')
    have hE_deriv : HasDerivAt E ((-(B / (1 + t) ^ (1 / 2 - μ))) * E t) t := by
      have hexp := ((hrpow_deriv.const_mul (B / (μ + 1 / 2))).neg).exp
      have hid : -(B / (μ + 1 / 2) * ((μ + 1 / 2) * (1 + t) ^ (μ + 1 / 2 - 1))) =
          -(B / (1 + t) ^ (1 / 2 - μ)) := by
        have hmu_ne : μ + 1 / 2 ≠ 0 := by linarith
        have hrp : (1 + t) ^ (μ + 1 / 2 - 1) = ((1 + t) ^ (1 / 2 - μ))⁻¹ := by
          rw [show μ + 1 / 2 - 1 = -(1 / 2 - μ) by ring, Real.rpow_neg h1t_pos.le]
        rw [hrp]
        field_simp
      rw [hid] at hexp
      simpa [E, mul_comm] using hexp
    refine ⟨B * w t * E t + φ t * (-(B / (1 + t) ^ (1 / 2 - μ)) * E t), hφ_deriv.mul hE_deriv, ?_⟩
    have hf_le_φ : f t ≤ φ t := by
      have hbt := hf_bound t ht0.le
      have hc_le : C * (1 + t) ^ D ≤ C * (1 + T) ^ D :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith [ht.2]) hD) hC
      dsimp only [φ, K, u, w]
      linarith
    have hden_pos : 0 < (1 + t) ^ (1 / 2 - μ) := Real.rpow_pos_of_pos h1t_pos _
    have hE_pos : 0 < E t := Real.exp_pos _
    have hid2 : B * w t * E t + φ t * (-(B / (1 + t) ^ (1 / 2 - μ)) * E t) =
        B * (f t - φ t) / (1 + t) ^ (1 / 2 - μ) * E t := by
      dsimp only [w]
      field_simp [hden_pos.ne']
      ring
    rw [hid2]
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hB.le (sub_nonpos.mpr hf_le_φ)) hden_pos.le)
      hE_pos.le
  have hAnti : AntitoneOn H (Icc (0 : ℝ) T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hH_cont
      (fun t ht => by
        obtain ⟨H', hd, _⟩ := hH_deriv t (by simpa [interior_Icc] using ht)
        exact hd.differentiableAt.differentiableWithinAt)
      (fun t ht => by
        obtain ⟨H', hd, hle⟩ := hH_deriv t (by simpa [interior_Icc] using ht)
        rwa [hd.deriv])
  have hHT_le_H0 : H T ≤ H 0 := hAnti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have hH0 : H 0 ≤ K := by
    have hu0 : u 0 = 0 := intervalIntegral.integral_same
    have hE0 : E 0 ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg (div_nonneg hB.le (by linarith)) (Real.rpow_nonneg (by norm_num) _)
    calc H 0 = K * E 0 := by simp [H, φ, hu0]
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left hE0 hK0
      _ = K := mul_one K
  have hfT : f T ≤ φ T := by
    have := hf_bound T hT
    dsimp only [φ, K, u, w]
    linarith
  have hET_pos : 0 < E T := Real.exp_pos _
  have hmul_le : f T * E T ≤ K :=
    (mul_le_mul_of_nonneg_right hfT hET_pos.le).trans (hHT_le_H0.trans hH0)
  have hinv : (E T)⁻¹ = Real.exp (B / (μ + 1 / 2) * (1 + T) ^ (μ + 1 / 2)) := by
    dsimp only [E]
    rw [← Real.exp_neg, neg_neg]
  calc f T = (f T * E T) * (E T)⁻¹ := by field_simp [hET_pos.ne']
    _ ≤ K * (E T)⁻¹ := mul_le_mul_of_nonneg_right hmul_le (inv_nonneg.mpr hET_pos.le)
    _ = Real.exp (B / (μ + 1 / 2) * (1 + T) ^ (μ + 1 / 2)) * (A + C * (1 + T) ^ D) := by
      rw [hinv, mul_comm]
