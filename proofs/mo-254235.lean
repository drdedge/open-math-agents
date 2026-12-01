import OMAStatements.S_mo_254235

private noncomputable def Xfun (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, Real.sin t; Real.sin t, -Real.cos t]

private noncomputable def Yfun (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-Real.sin t, Real.cos t; Real.cos t, Real.sin t]

private lemma Xfun_sq (t : ℝ) : Xfun t * Xfun t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Xfun, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · rw [← sq, ← sq, Real.cos_sq_add_sin_sq]
  · ring
  · ring
  · rw [← sq, ← sq, Real.sin_sq_add_cos_sq]

private lemma Xfun_cube (t : ℝ) : Xfun t ^ 3 - Xfun t = 0 := by
  have h3 : Xfun t ^ 3 = (Xfun t * Xfun t) * Xfun t := by
    rw [pow_succ, pow_two]
  rw [h3, Xfun_sq, one_mul, sub_self]

theorem OMA.solution : type_of% @OMA.S_mo_254235.main := by
  refine ⟨Xfun, Yfun, 2 * Real.pi, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Xfun, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Yfun, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · refine ⟨0, Real.pi, fun h => ?_⟩
    have h0 := congrArg (fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ => p.1 0 0) h
    simp [Xfun] at h0
    norm_num at h0
  · intro t i j
    rw [Xfun_cube, sub_zero]
    fin_cases i <;> fin_cases j
    · refine ⟨Real.hasDerivAt_cos t, ?_⟩
      simpa [Xfun, Yfun, Pi.neg_def] using (Real.hasDerivAt_sin t).neg
    · exact ⟨Real.hasDerivAt_sin t, Real.hasDerivAt_cos t⟩
    · exact ⟨Real.hasDerivAt_sin t, Real.hasDerivAt_cos t⟩
    · refine ⟨?_, by simpa [Xfun, Yfun] using Real.hasDerivAt_sin t⟩
      simpa [Xfun, Yfun, Pi.neg_def] using (Real.hasDerivAt_cos t).neg
  · intro t ⟨hXd, hYd⟩
    have h1 : Real.sin t = 0 := by
      have := hXd (show (0 : Fin 2) ≠ 1 by decide)
      simpa [Xfun] using this
    have h2 : Real.cos t = 0 := by
      have := hYd (show (0 : Fin 2) ≠ 1 by decide)
      simpa [Yfun] using this
    have hsq := Real.sin_sq_add_cos_sq t
    rw [h1, h2] at hsq
    norm_num at hsq
