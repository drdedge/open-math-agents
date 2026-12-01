import OMAStatements.S_mo_255310

open OMA.S_mo_255310

private lemma coeff_X_mul_zero' (f : PowerSeries ℚ) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [PowerSeries.coeff_mul]
  simp [PowerSeries.coeff_X]

private lemma coeff_X_mul_succ' (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1, n)]
  · simp [PowerSeries.coeff_X]
  · intro ⟨a, b⟩ hab hne
    simp at hab
    have ha : a ≠ 1 := fun h => hne (Prod.ext h (by omega))
    simp [PowerSeries.coeff_X, ha]
  · intro h; simp at h; omega

theorem OMA.solution : type_of% @OMA.S_mo_255310.main := by
  ext n
  rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, sq, mul_assoc]
  rcases n with _ | _ | k
  · simp [fibSeries, PowerSeries.coeff_X, coeff_X_mul_zero']
  · simp [fibSeries, PowerSeries.coeff_X, coeff_X_mul_succ', coeff_X_mul_zero']
  · rw [coeff_X_mul_succ', coeff_X_mul_succ', coeff_X_mul_succ']
    simp only [fibSeries, PowerSeries.coeff_mk, PowerSeries.coeff_X,
      show k + 2 ≠ 1 by omega, ↓reduceIte, Nat.fib_add_two]
    push_cast
    ring
