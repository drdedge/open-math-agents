import OMAStatements.S_arxiv_2609_30853

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30853.main := by
  intro e hnonneg hinit hstep n
  have hsmall : e 0 ≤ 1 / 8 := hinit.trans (by norm_num)
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : (1 / 2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hbound : e n ≤ 1 / 8 :=
      ih.trans ((mul_le_of_le_one_left (hnonneg 0) hpow).trans hsmall)
    rw [pow_succ]
    have hhalve : 4 * (e n)^2 ≤ e n / 2 := by
      nlinarith [mul_nonneg (hnonneg n) (sub_nonneg.mpr hbound)]
    exact (hstep n).trans (hhalve.trans (by linarith))
