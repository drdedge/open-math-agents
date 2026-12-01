import OMAStatements.S_mo_413621

open Filter Matrix
open scoped Topology
open OMA.S_mo_413621

private noncomputable def matA (n : ℕ) : M :=
  let k : ℂ := ((n + 1 : ℕ) : ℂ)
  !![0, 1 / k, 0;
     0, 1 / k ^ 2, (Complex.I - 1) / k;
     0, 0, Complex.I / k ^ 2]

private noncomputable def matB (n : ℕ) : M :=
  let k : ℂ := ((n + 1 : ℕ) : ℂ)
  !![0, 1 / k, -2;
     0, 1 / k ^ 2, (-Complex.I - 1) / k;
     0, 0, -Complex.I / k ^ 2]

private noncomputable def matP (n : ℕ) : M :=
  let k : ℂ := ((n + 1 : ℕ) : ℂ)
  !![1, k, -Complex.I * k ^ 2;
     0, 1, k;
     0, 0, 1]

private noncomputable def vecD (n : ℕ) : Fin 3 → ℂ :=
  let k : ℂ := ((n + 1 : ℕ) : ℂ)
  ![0, 1 / k ^ 2, Complex.I / k ^ 2]

private noncomputable def matLtrue : M :=
  !![0, 0, -2;
     0, 0, 0;
     0, 0, 0]

private lemma tendsto_inv_nat_succ_complex :
    Tendsto (fun n : ℕ => (1 : ℂ) / ((n + 1 : ℕ) : ℂ)) atTop (𝓝 0) := by
  have hreal : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
    exact h.comp (tendsto_add_atTop_nat 1)
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  simpa [Function.comp_def] using hc

private lemma tendsto_const_div_nat_succ_complex (c : ℂ) :
    Tendsto (fun n : ℕ => c / ((n + 1 : ℕ) : ℂ)) atTop (𝓝 0) := by
  have h := tendsto_inv_nat_succ_complex.const_mul c
  simpa [div_eq_mul_inv] using h

private lemma tendsto_const_div_nat_succ_sq_complex (c : ℂ) :
    Tendsto (fun n : ℕ => c / (((n + 1 : ℕ) : ℂ) ^ 2)) atTop (𝓝 0) := by
  have h := (tendsto_inv_nat_succ_complex.mul tendsto_inv_nat_succ_complex).const_mul c
  simpa [div_eq_mul_inv, sq, mul_assoc] using h

theorem OMA.solution : type_of% @OMA.S_mo_413621.main := by
  let A : Bool → ℕ → M := fun b n => if b then matA n else 0
  let B : Bool → ℕ → M := fun b n => if b then matB n else 0
  let L : Bool → M := fun b => if b then matLtrue else 0
  refine ⟨A, B, L, ?_, ?_⟩
  · intro h
    have h02 := congrFun (congrFun h 0) 2
    simp [L, matLtrue] at h02
  · intro b
    cases b
    · refine ⟨?_, ?_, ?_⟩
      · intro n
        refine ⟨1, 0, by simp, by simp [A], by simp [B]⟩
      · simpa [A] using (tendsto_const_nhds (x := (0 : M)) (f := atTop))
      · simpa [B, L] using (tendsto_const_nhds (x := (0 : M)) (f := atTop))
    · refine ⟨?_, ?_, ?_⟩
      · intro n
        refine ⟨matP n, vecD n, ?_, ?_, ?_⟩
        · simp [matP, Matrix.det_fin_three]
        · have hk : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [A, matA, matP, vecD, Matrix.mul_apply, Fin.sum_univ_three] <;>
            field_simp [hk] <;>
            ring_nf <;>
            simp [Complex.I_sq]
        · have hk : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [B, matB, matP, vecD, Matrix.mul_apply, Fin.sum_univ_three] <;>
            field_simp [hk] <;>
            ring_nf <;>
            simp [Complex.I_sq]
      · exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => by
          fin_cases i <;> fin_cases j
          · simpa [A, matA] using (tendsto_const_nhds (x := (0 : ℂ)) (f := atTop))
          · simpa [A, matA] using tendsto_const_div_nat_succ_complex 1
          · simpa [A, matA] using (tendsto_const_nhds (x := (0 : ℂ)) (f := atTop))
          · simpa [A, matA] using (tendsto_const_nhds (x := (0 : ℂ)) (f := atTop))
          · simpa [A, matA] using tendsto_const_div_nat_succ_sq_complex 1
          · simpa [A, matA] using tendsto_const_div_nat_succ_complex (Complex.I - 1)
          · simpa [A, matA] using (tendsto_const_nhds (x := (0 : ℂ)) (f := atTop))
          · simpa [A, matA] using (tendsto_const_nhds (x := (0 : ℂ)) (f := atTop))
          · simpa [A, matA] using tendsto_const_div_nat_succ_sq_complex Complex.I
      · exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => by
          fin_cases i <;> fin_cases j
          · simpa [B, matB, L, matLtrue] using (tendsto_const_nhds (x := (0 : ℂ)) (f := atTop))
          · simpa [B, matB, L, matLtrue] using tendsto_const_div_nat_succ_complex 1
          · simpa [B, matB, L, matLtrue] using (tendsto_const_nhds (x := (-2 : ℂ)) (f := atTop))
          · simpa [B, matB, L, matLtrue] using (tendsto_const_nhds (x := (0 : ℂ)) (f := atTop))
          · simpa [B, matB, L, matLtrue] using tendsto_const_div_nat_succ_sq_complex 1
          · simpa [B, matB, L, matLtrue] using tendsto_const_div_nat_succ_complex (-Complex.I - 1)
          · simpa [B, matB, L, matLtrue] using (tendsto_const_nhds (x := (0 : ℂ)) (f := atTop))
          · simpa [B, matB, L, matLtrue] using (tendsto_const_nhds (x := (0 : ℂ)) (f := atTop))
          · simpa [B, matB, L, matLtrue] using tendsto_const_div_nat_succ_sq_complex (-Complex.I)
