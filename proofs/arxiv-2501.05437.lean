import OMAStatements.S_arxiv_2501_05437

namespace OMA_arxiv_2501_05437

open Filter Topology Set

lemma cauchy_mvt_diff (f f' : ℝ → ℝ) (ν : ℝ) (hν : 1 < ν) {T₀ x y : ℝ}
    (hT₀ : 0 < T₀) (hxy : x < y) (hxT : T₀ ≤ x)
    (hderiv : ∀ t, T₀ ≤ t → HasDerivAt f (f' t) t) :
    ∃ c ∈ Ioo x y,
      f y - f x = (c ^ ν * f' c) * ((y ^ (1 - ν) - x ^ (1 - ν)) / (1 - ν)) := by
  let g : ℝ → ℝ := fun t => t ^ (1 - ν) / (1 - ν)
  let g' : ℝ → ℝ := fun t => t ^ (-ν)
  have h1ν : 1 - ν ≠ 0 := by linarith
  have hf_cont : ContinuousOn f (Icc x y) := fun t ht =>
    (hderiv t (hxT.trans ht.1)).continuousAt.continuousWithinAt
  have hf_diff : ∀ t ∈ Ioo x y, HasDerivAt f (f' t) t := fun t ht =>
    hderiv t (hxT.trans ht.1.le)
  have hg_cont : ContinuousOn g (Icc x y) := by
    refine ContinuousOn.div_const ?_ (1 - ν)
    intro t ht
    have ht0 : t ≠ 0 := by linarith [hT₀, hxT, ht.1]
    exact (Real.continuousAt_rpow_const t (1 - ν) (Or.inl ht0)).continuousWithinAt
  have hg_diff : ∀ t ∈ Ioo x y, HasDerivAt g (g' t) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [hT₀, hxT, ht.1]
    have hd := ((hasDerivAt_id t).rpow_const (p := 1 - ν) (Or.inl ht0.ne')).div_const (1 - ν)
    have hval : 1 * (1 - ν) * t ^ (1 - ν - 1) / (1 - ν) = g' t := by
      dsimp only [g']
      rw [show 1 - ν - 1 = -ν by ring]
      field_simp
    simpa [g] using hd.congr_deriv hval
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hxy hf_cont hf_diff g g' hg_cont hg_diff
  have hc_pos : 0 < c := by linarith [hT₀, hxT, hc.1]
  have hcν_pos : 0 < c ^ ν := Real.rpow_pos_of_pos hc_pos ν
  refine ⟨c, hc, ?_⟩
  have hrp : g' c = (c ^ ν)⁻¹ := by
    dsimp only [g']
    rw [Real.rpow_neg hc_pos.le]
  rw [hrp] at hratio
  dsimp only [g] at hratio
  calc f y - f x = (f y - f x) * (c ^ ν)⁻¹ * c ^ ν := by field_simp [hcν_pos.ne']
    _ = ((y ^ (1 - ν) / (1 - ν) - x ^ (1 - ν) / (1 - ν)) * f' c) * c ^ ν := by
        rw [← hratio]
    _ = (c ^ ν * f' c) * ((y ^ (1 - ν) - x ^ (1 - ν)) / (1 - ν)) := by ring

end OMA_arxiv_2501_05437

open Filter Topology Set in

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_05437.main := by
  intro f f' ν a hν hev_deriv htend
  rw [Filter.eventually_atTop] at hev_deriv
  obtain ⟨T₀', hT₀'⟩ := hev_deriv
  obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
  let T₀ : ℝ := max (max T₀' X₀) 1
  have hT₀_pos : 0 < T₀ := by linarith [le_max_right (max T₀' X₀) 1]
  have hderiv : ∀ t, T₀ ≤ t → HasDerivAt f (f' t) t := fun t ht =>
    hT₀' t (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht)
  have hM : ∀ t, T₀ ≤ t → |t ^ ν * f' t| ≤ |a| + 1 := by
    intro t ht
    have hlt := hX₀ t (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht)
    rw [Real.dist_eq] at hlt
    have hab := abs_sub_abs_le_abs_sub (t ^ ν * f' t) a
    linarith
  have hν_neg : 1 - ν < 0 := by linarith
  have htend_rpow : Tendsto (fun t : ℝ => t ^ (1 - ν)) atTop (𝓝 0) := by
    refine (tendsto_rpow_neg_atTop (show 0 < ν - 1 by linarith)).congr fun x => ?_
    rw [show -(ν - 1) = 1 - ν by ring]
  have hbound : ∀ x y : ℝ, T₀ ≤ x → x ≤ y →
      |f y - f x| ≤ (|a| + 1) / (ν - 1) * x ^ (1 - ν) := by
    intro x y hx hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
      exact mul_nonneg (div_nonneg (by positivity) (by linarith))
        (Real.rpow_nonneg (by linarith) _)
    · obtain ⟨c, hc, hdiff⟩ := OMA_arxiv_2501_05437.cauchy_mvt_diff f f' ν hν hT₀_pos hlt hx hderiv
      have hcT : T₀ ≤ c := hx.trans hc.1.le
      have hM_c : |c ^ ν * f' c| ≤ |a| + 1 := hM c hcT
      have hx_pos : 0 < x := by linarith
      have hy_pos : 0 < y := by linarith
      have hy_le_x : y ^ (1 - ν) ≤ x ^ (1 - ν) :=
        Real.rpow_le_rpow_of_nonpos hx_pos hlt.le hν_neg.le
      have hy_nonneg : 0 ≤ y ^ (1 - ν) := Real.rpow_nonneg hy_pos.le _
      have hrhs_abs : |(y ^ (1 - ν) - x ^ (1 - ν)) / (1 - ν)| =
          (x ^ (1 - ν) - y ^ (1 - ν)) / (ν - 1) := by
        have h1ν : 1 - ν ≠ 0 := by linarith
        have hν1 : ν - 1 ≠ 0 := by linarith
        rw [show (y ^ (1 - ν) - x ^ (1 - ν)) / (1 - ν) =
            (x ^ (1 - ν) - y ^ (1 - ν)) / (ν - 1) by field_simp [h1ν, hν1]; ring]
        exact abs_of_nonneg (div_nonneg (by linarith) (by linarith))
      rw [hdiff, abs_mul, hrhs_abs]
      calc |c ^ ν * f' c| * ((x ^ (1 - ν) - y ^ (1 - ν)) / (ν - 1))
          ≤ (|a| + 1) * ((x ^ (1 - ν) - y ^ (1 - ν)) / (ν - 1)) :=
            mul_le_mul_of_nonneg_right hM_c (div_nonneg (by linarith) (by linarith))
        _ ≤ (|a| + 1) * (x ^ (1 - ν) / (ν - 1)) := by
            gcongr
            linarith
        _ = (|a| + 1) / (ν - 1) * x ^ (1 - ν) := by ring
  let seq : ℕ → ℝ := fun n => f (n : ℝ)
  have hcauchy_seq : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε' : 0 < ε / ((|a| + 1) / (ν - 1) + 1) := div_pos hε (by positivity)
    obtain ⟨X, hX⟩ := (Metric.tendsto_atTop.mp htend_rpow) (ε / ((|a| + 1) / (ν - 1) + 1)) hε'
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max T₀ X)
    refine ⟨N₀, fun m hm n hn => ?_⟩
    have hmT : T₀ ≤ (m : ℝ) := (le_max_left _ _).trans (hN₀.le.trans (by exact_mod_cast hm))
    have hnT : T₀ ≤ (n : ℝ) := (le_max_left _ _).trans (hN₀.le.trans (by exact_mod_cast hn))
    have hmX : X ≤ (m : ℝ) := (le_max_right _ _).trans (hN₀.le.trans (by exact_mod_cast hm))
    have hnX : X ≤ (n : ℝ) := (le_max_right _ _).trans (hN₀.le.trans (by exact_mod_cast hn))
    have hr_bound : ∀ k : ℕ, X ≤ (k : ℝ) → ((|a| + 1) / (ν - 1)) * (k : ℝ) ^ (1 - ν) < ε := by
      intro k hkX
      have hk := hX (k : ℝ) hkX
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hk
      have hpos1 : (|a| + 1) / (ν - 1) < (|a| + 1) / (ν - 1) + 1 := by linarith
      calc ((|a| + 1) / (ν - 1)) * (k : ℝ) ^ (1 - ν)
          < ((|a| + 1) / (ν - 1) + 1) * (ε / ((|a| + 1) / (ν - 1) + 1)) := by
            rcases eq_or_lt_of_le (Real.rpow_nonneg (Nat.cast_nonneg k) (1 - ν)) with hz | hp
            · rw [← hz, mul_zero]
              positivity
            · exact mul_lt_mul' hpos1.le hk (Real.rpow_nonneg (Nat.cast_nonneg k) _) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]
      exact this n hn m hm hnT hmT hnX hmX (le_of_not_ge hmn)
    rw [Real.dist_eq]
    have hb := hbound (m : ℝ) (n : ℝ) hmT (by exact_mod_cast hmn)
    dsimp only [seq]
    rw [abs_sub_comm]
    exact hb.trans_lt (hr_bound m hmX)
  obtain ⟨L, hL_seq⟩ := cauchySeq_tendsto_of_complete hcauchy_seq
  have hL_real : Tendsto f atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hL_seq) (ε / 2) hε2
    have hε' : 0 < (ε / 2) / ((|a| + 1) / (ν - 1) + 1) := div_pos hε2 (by positivity)
    obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp htend_rpow) ((ε / 2) / ((|a| + 1) / (ν - 1) + 1)) hε'
    refine ⟨max (max T₀ X₁) (N₁ : ℝ), fun x hx => ?_⟩
    have hxT : T₀ ≤ x := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hx
    have hxX : X₁ ≤ x := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hx
    have hxN : (N₁ : ℝ) ≤ x := (le_max_right _ _).trans hx
    let n := Nat.ceil x
    have hxn : x ≤ (n : ℝ) := Nat.le_ceil x
    have hNn : N₁ ≤ n := by exact_mod_cast (hxN.trans hxn)
    have h1 : |f n - L| < ε / 2 := by
      simpa [Real.dist_eq, seq] using hN₁ n hNn
    have h2 : |f x - f n| ≤ ((|a| + 1) / (ν - 1)) * x ^ (1 - ν) := by
      rw [abs_sub_comm]
      exact hbound x n hxT hxn
    have hx_rpow := hX₁ x hxX
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx_rpow
    have h3 : ((|a| + 1) / (ν - 1)) * x ^ (1 - ν) < ε / 2 := by
      have hpos1 : (|a| + 1) / (ν - 1) ≤ (|a| + 1) / (ν - 1) + 1 := by linarith
      calc ((|a| + 1) / (ν - 1)) * x ^ (1 - ν)
          ≤ ((|a| + 1) / (ν - 1) + 1) * x ^ (1 - ν) :=
            mul_le_mul_of_nonneg_right hpos1 (Real.rpow_nonneg (by linarith) _)
        _ < ((|a| + 1) / (ν - 1) + 1) * ((ε / 2) / ((|a| + 1) / (ν - 1) + 1)) :=
            mul_lt_mul_of_pos_left hx_rpow (by positivity)
        _ = ε / 2 := mul_div_cancel₀ (ε / 2) (by positivity)
    rw [Real.dist_eq]
    calc |f x - L| = |(f x - f n) + (f n - L)| := by ring_nf
      _ ≤ |f x - f n| + |f n - L| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (h2.trans_lt h3) h1
      _ = ε := add_halves ε
  refine ⟨L, hL_real, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := (ε / 2) * (ν - 1)
  have hδ : 0 < δ := mul_pos (half_pos hε) (by linarith)
  obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp htend) δ hδ
  refine ⟨max T₀ X₂, fun x hx => ?_⟩
  have hxT : T₀ ≤ x := (le_max_left _ _).trans hx
  have hxX : X₂ ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have h_ev_le : ∀ᶠ y in atTop,
      |(f y - f x) - a * ((y ^ (1 - ν) - x ^ (1 - ν)) / (1 - ν))| ≤
        δ * ((x ^ (1 - ν) - y ^ (1 - ν)) / (ν - 1)) := by
    rw [Filter.eventually_atTop]
    refine ⟨x + 1, fun y hy => ?_⟩
    have hlt : x < y := by linarith
    obtain ⟨c, hc, hdiff⟩ := OMA_arxiv_2501_05437.cauchy_mvt_diff f f' ν hν hT₀_pos hlt hxT hderiv
    have hcX : X₂ ≤ c := hxX.trans hc.1.le
    have hca : |c ^ ν * f' c - a| < δ := by
      simpa [Real.dist_eq] using hX₂ c hcX
    have hy_le_x : y ^ (1 - ν) ≤ x ^ (1 - ν) :=
      Real.rpow_le_rpow_of_nonpos hx_pos hlt.le hν_neg.le
    have hrhs_abs : |(y ^ (1 - ν) - x ^ (1 - ν)) / (1 - ν)| =
        (x ^ (1 - ν) - y ^ (1 - ν)) / (ν - 1) := by
      have h1ν : 1 - ν ≠ 0 := by linarith
      have hν1 : ν - 1 ≠ 0 := by linarith
      rw [show (y ^ (1 - ν) - x ^ (1 - ν)) / (1 - ν) =
          (x ^ (1 - ν) - y ^ (1 - ν)) / (ν - 1) by field_simp [h1ν, hν1]; ring]
      exact abs_of_nonneg (div_nonneg (by linarith) (by linarith))
    rw [hdiff, ← sub_mul, abs_mul, hrhs_abs]
    exact mul_le_mul_of_nonneg_right hca.le (div_nonneg (by linarith) (by linarith))
  have htend_lhs : Tendsto (fun y => |(f y - f x) - a * ((y ^ (1 - ν) - x ^ (1 - ν)) / (1 - ν))|)
      atTop (𝓝 |(L - f x) - a * ((0 - x ^ (1 - ν)) / (1 - ν))|) := by
    exact (((hL_real.sub tendsto_const_nhds).sub
      (tendsto_const_nhds.mul ((htend_rpow.sub tendsto_const_nhds).div_const _))).abs)
  have htend_rhs : Tendsto (fun y => δ * ((x ^ (1 - ν) - y ^ (1 - ν)) / (ν - 1)))
      atTop (𝓝 (δ * ((x ^ (1 - ν) - 0) / (ν - 1)))) := by
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.sub htend_rpow).div_const _)
  have hle_lim : |(L - f x) - a * ((0 - x ^ (1 - ν)) / (1 - ν))| ≤
      δ * ((x ^ (1 - ν) - 0) / (ν - 1)) :=
    le_of_tendsto_of_tendsto htend_lhs htend_rhs h_ev_le
  have h1ν_ne : 1 - ν ≠ 0 := by linarith
  have hxν_pos : 0 < x ^ (ν - 1) := Real.rpow_pos_of_pos hx_pos _
  have hprod : x ^ (ν - 1) * x ^ (1 - ν) = 1 := by
    rw [← Real.rpow_add hx_pos]
    simp
  have hlhs_eq : x ^ (ν - 1) * |(L - f x) - a * ((0 - x ^ (1 - ν)) / (1 - ν))| =
      |x ^ (ν - 1) * (f x - L) - a / (1 - ν)| := by
    rw [← abs_of_pos hxν_pos, ← abs_mul]
    rw [abs_of_pos hxν_pos]
    rw [← abs_neg (x ^ (ν - 1) * (f x - L) - a / (1 - ν))]
    congr 1
    calc x ^ (ν - 1) * ((L - f x) - a * ((0 - x ^ (1 - ν)) / (1 - ν)))
        = -(x ^ (ν - 1) * (f x - L)) + (a / (1 - ν)) * (x ^ (ν - 1) * x ^ (1 - ν)) := by ring
      _ = -(x ^ (ν - 1) * (f x - L) - a / (1 - ν)) := by rw [hprod]; ring
  have hrhs_eq : x ^ (ν - 1) * (δ * ((x ^ (1 - ν) - 0) / (ν - 1))) = ε / 2 := by
    have hν1_ne : ν - 1 ≠ 0 := by linarith
    dsimp only [δ]
    calc x ^ (ν - 1) * ((ε / 2 * (ν - 1)) * ((x ^ (1 - ν) - 0) / (ν - 1)))
        = (ε / 2) * ((ν - 1) / (ν - 1)) * (x ^ (ν - 1) * x ^ (1 - ν)) := by ring
      _ = ε / 2 := by rw [div_self hν1_ne, hprod]; ring
  rw [Real.dist_eq, ← hlhs_eq]
  have hmul := mul_le_mul_of_nonneg_left hle_lim hxν_pos.le
  rw [hrhs_eq] at hmul
  linarith
