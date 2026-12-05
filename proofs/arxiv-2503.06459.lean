import OMAStatements.S_arxiv_2503_06459

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_06459.main := by
  intro z hz
  let y := 1 - Real.exp (-z)
  change |Real.log y| ≤ _
  have hex (x : ℝ) : (1 + x) * Real.exp (-x) ≤ 1 := by
    calc
      _ ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp x]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hfrac : z / (1 + z) ≤ y := by
    apply (div_le_iff₀ (by linarith : 0 < 1 + z)).2
    dsimp [y]
    nlinarith [hex z]
  have hy : 0 < y := (div_pos hz (by linarith)).trans_le hfrac
  have hlog : Real.log y ≤ 0 := Real.log_nonpos hy.le
    (by dsimp [y]; linarith [(Real.exp_pos (-z)).le])
  rw [abs_of_nonpos hlog]
  by_cases h : z ≤ 1
  · have hl : z / 2 ≤ y := le_trans
      ((le_div_iff₀ (by linarith : 0 < 1 + z)).2
        (by nlinarith [mul_nonneg hz.le (sub_nonneg.mpr h)])) hfrac
    have hlogs := Real.log_le_log (by positivity : 0 < z / 2) hl
    rw [Real.log_div hz.ne' (by norm_num)] at hlogs
    apply le_trans _ (le_max_right _ _)
    rw [Real.log_div (by norm_num) hz.ne']
    linarith
  · have hl : (1 / 2 : ℝ) ≤ y := le_trans
      ((le_div_iff₀ (by linarith : 0 < 1 + z)).2 (by linarith [lt_of_not_ge h])) hfrac
    have hl' : Real.exp (-1) ≤ y := le_trans (by linarith [hex 1]) hl
    have hh := Real.log_le_log (Real.exp_pos _) hl'
    rw [Real.log_exp] at hh
    exact le_trans (by linarith) (le_max_left _ _)
