import OMAStatements.S_arxiv_2512_19421

namespace OMA_arxiv_2512_19421

open Set

lemma rpow_mvt_bounds {c₁ c₂ α β q : ℝ} (hc₁ : 0 < c₁) (hβ : c₁ ≤ β) (hβα : β ≤ α) (hα : α ≤ c₂)
    (lo hi : ℝ)
    (hderiv : ∀ x ∈ Icc β α, lo ≤ q * x ^ (q - 1) ∧ q * x ^ (q - 1) ≤ hi) :
    lo * (α - β) ≤ α ^ q - β ^ q ∧ α ^ q - β ^ q ≤ hi * (α - β) := by
  rcases eq_or_lt_of_le hβα with rfl | hlt
  · simp
  · have hd : ∀ x ∈ Icc β α, HasDerivWithinAt (fun t : ℝ => t ^ q) (q * x ^ (q - 1)) (Icc β α) x := by
      intro x hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      exact (Real.hasDerivAt_rpow_const (Or.inl hx0)).hasDerivWithinAt
    have hcont : ContinuousOn (fun t : ℝ => t ^ q) (Icc β α) := by
      intro x hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      exact (Real.continuousAt_rpow_const x q (Or.inl hx0)).continuousWithinAt
    have hmvt : ∃ c ∈ Ioo β α, q * c ^ (q - 1) = (α ^ q - β ^ q) / (α - β) :=
      exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ q) (fun x => q * x ^ (q - 1)) hlt hcont
        (fun x hx => by
          have hx0 : x ≠ 0 := by linarith [hx.1]
          exact Real.hasDerivAt_rpow_const (Or.inl hx0))
    obtain ⟨c, hc, hslope⟩ := hmvt
    have hbnd := hderiv c (Ioo_subset_Icc_self hc)
    have hsub : 0 < α - β := sub_pos.mpr hlt
    rw [hslope, le_div_iff₀ hsub, div_le_iff₀ hsub] at hbnd
    exact hbnd

end OMA_arxiv_2512_19421

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_19421.main := by
  intro c₁ c₂ α β q hc₁ hβ hβα hα
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ (hβ.trans (hβα.trans hα))
  refine ⟨?_, ?_⟩
  · intro hq1
    refine OMA_arxiv_2512_19421.rpow_mvt_bounds hc₁ hβ hβα hα
      (q * (c₁ ^ q / c₂)) (q * (c₂ ^ q / c₁)) fun x hx => ?_
    have hcx₁ : c₁ ≤ x := hβ.trans hx.1
    have hcx₂ : x ≤ c₂ := hx.2.trans hα
    have hq0 : 0 ≤ q := by linarith
    have hqm1 : 0 ≤ q - 1 := by linarith
    have hc₁_rpow : c₁ ^ (q - 1) = c₁ ^ q / c₁ := by
      rw [Real.rpow_sub hc₁, Real.rpow_one]
    have hc₂_rpow : c₂ ^ (q - 1) = c₂ ^ q / c₂ := by
      rw [Real.rpow_sub hc₂, Real.rpow_one]
    have hle1 : c₁ ^ (q - 1) ≤ x ^ (q - 1) :=
      Real.rpow_le_rpow hc₁.le hcx₁ hqm1
    have hle2 : x ^ (q - 1) ≤ c₂ ^ (q - 1) :=
      Real.rpow_le_rpow (by linarith) hcx₂ hqm1
    have hsub1 : c₁ ^ q / c₂ ≤ c₁ ^ q / c₁ :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hc₁.le q) hc₁ (by linarith)
    have hsub2 : c₂ ^ q / c₂ ≤ c₂ ^ q / c₁ :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hc₂.le q) hc₁ (by linarith)
    constructor
    · exact mul_le_mul_of_nonneg_left (by linarith [hc₁_rpow]) hq0
    · exact mul_le_mul_of_nonneg_left (by linarith [hc₂_rpow]) hq0
  · intro hq0 hq1
    refine OMA_arxiv_2512_19421.rpow_mvt_bounds hc₁ hβ hβα hα
      (q * (c₁ / c₂ ^ (2 - q))) (q * (c₂ / c₁ ^ (2 - q))) fun x hx => ?_
    have hcx₁ : c₁ ≤ x := hβ.trans hx.1
    have hcx₂ : x ≤ c₂ := hx.2.trans hα
    have hx0 : 0 < x := by linarith
    have hqm1_neg : q - 1 ≤ 0 := by linarith
    have hle1 : c₂ ^ (q - 1) ≤ x ^ (q - 1) :=
      Real.rpow_le_rpow_of_nonpos hx0 hcx₂ hqm1_neg
    have hle2 : x ^ (q - 1) ≤ c₁ ^ (q - 1) :=
      Real.rpow_le_rpow_of_nonpos hc₁ hcx₁ hqm1_neg
    have hc₂_rpow : c₂ ^ (q - 1) = c₂ / c₂ ^ (2 - q) := by
      have : (q - 1 : ℝ) = 1 - (2 - q) := by ring
      rw [this, Real.rpow_sub hc₂, Real.rpow_one]
    have hc₁_rpow : c₁ ^ (q - 1) = c₁ / c₁ ^ (2 - q) := by
      have : (q - 1 : ℝ) = 1 - (2 - q) := by ring
      rw [this, Real.rpow_sub hc₁, Real.rpow_one]
    have hsub1 : c₁ / c₂ ^ (2 - q) ≤ c₂ / c₂ ^ (2 - q) :=
      div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg hc₂.le _)
    have hsub2 : c₁ / c₁ ^ (2 - q) ≤ c₂ / c₁ ^ (2 - q) :=
      div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg hc₁.le _)
    constructor
    · exact mul_le_mul_of_nonneg_left (by linarith [hc₂_rpow]) hq0.le
    · exact mul_le_mul_of_nonneg_left (by linarith [hc₁_rpow]) hq0.le
