import OMAStatements.S_mo_431214

theorem OMA.solution : type_of% @OMA.S_mo_431214.main := by
  intro a b c l u
  let F : ℝ → ℝ := fun x => a * x ^ 3 / 3 + b * x ^ 2 / 2 + c * x
  have hderiv : ∀ x ∈ Set.uIcc l u, HasDerivAt F (a * x ^ 2 + b * x + c) x := fun x _ => by
    have h1 : HasDerivAt (fun y => a * y ^ 3 / 3) (a * x ^ 2) x := by
      have := ((hasDerivAt_pow 3 x).const_mul a).div_const 3
      refine this.congr_deriv ?_
      simp only [Nat.reduceSub, Nat.cast_ofNat]
      ring
    have h2 : HasDerivAt (fun y => b * y ^ 2 / 2) (b * x) x := by
      have := ((hasDerivAt_pow 2 x).const_mul b).div_const 2
      refine this.congr_deriv ?_
      simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
      ring
    have h3 : HasDerivAt (fun y => c * y) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    exact (h1.add h2).add h3
  have hint : IntervalIntegrable (fun x => a * x ^ 2 + b * x + c) MeasureTheory.volume l u :=
    (by fun_prop : Continuous fun x => a * x ^ 2 + b * x + c).intervalIntegrable l u
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  ring
