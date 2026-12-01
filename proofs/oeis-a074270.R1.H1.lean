import OMAReductions.R_oeis_a074270_R1

theorem OMA.solution : OMA.R_oeis_a074270_R1.H1 := by
  intro P hP hdeg
  set b : ℤ := P.coeff 0
  set a : ℤ := P.coeff 1
  have hP_eq : ∀ x : ℤ, P.eval x = a * x + b := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (n := 2) (by omega)]
    simp [Finset.sum_range_succ, a, b, mul_comm, add_comm]
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb0
      apply hP
      ext n
      rcases n with _ | _ | n
      · exact hb0
      · exact ha
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    refine ⟨b.natAbs, Int.natAbs_pos.mpr hb, ?_, ?_⟩
    · rw [hP_eq, ha, zero_mul, zero_add]; exact hb
    · intro p hp hdvd
      rw [hP_eq, ha, zero_mul, zero_add] at hdvd
      have hdvdN : p ∣ b.natAbs := Int.natCast_dvd.mp hdvd
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hdvdN
  · set X₀ : ℕ := b.natAbs + 1
    set v : ℤ := a * (X₀ : ℤ) + b
    have hv_ge : a.natAbs ≤ v.natAbs := by
      have ha_abs : (a.natAbs : ℤ) = |a| := Int.natCast_natAbs a
      have hb_abs : (b.natAbs : ℤ) = |b| := Int.natCast_natAbs b
      have hv_abs : (v.natAbs : ℤ) = |v| := Int.natCast_natAbs v
      have htri : |a| * (X₀ : ℤ) - |b| ≤ |a * (X₀ : ℤ) + b| := by
        have h1 : |a * (X₀ : ℤ)| - |b| ≤ |a * (X₀ : ℤ) + b| := by
          have := abs_sub_abs_le_abs_add (a * (X₀ : ℤ)) b
          linarith
        have hX0_abs : |(X₀ : ℤ)| = (X₀ : ℤ) := abs_of_nonneg (Nat.cast_nonneg X₀)
        rw [abs_mul, hX0_abs] at h1
        exact h1
      have hX0 : (X₀ : ℤ) = |b| + 1 := by simp [X₀, hb_abs]
      have ha1 : (1 : ℤ) ≤ |a| := by
        have : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
        omega
      have hmul : |a| ≤ |a| * (|b| + 1) - |b| := by nlinarith [abs_nonneg b]
      have hfinal : (a.natAbs : ℤ) ≤ (v.natAbs : ℤ) := by
        rw [ha_abs, hv_abs]
        calc
          |a| ≤ |a| * (|b| + 1) - |b| := hmul
          _ = |a| * (X₀ : ℤ) - |b| := by rw [hX0]
          _ ≤ |v| := htri
      exact_mod_cast hfinal
    have hv_ne : v ≠ 0 := by
      intro hv0
      rw [hv0] at hv_ge
      simp at hv_ge
      exact ha hv_ge
    have hsign : a * (v.natAbs : ℤ) = (a.natAbs : ℤ) * v := by
      have hX0 : (X₀ : ℤ) = (b.natAbs : ℤ) + 1 := by simp [X₀]
      have hb_le : -(b.natAbs : ℤ) ≤ b ∧ b ≤ (b.natAbs : ℤ) := by
        constructor
        · linarith [neg_abs_le b, Int.natCast_natAbs b]
        · linarith [le_abs_self b, Int.natCast_natAbs b]
      rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
      · have hv_neg : v < 0 := by
          have : a ≤ -1 := by omega
          nlinarith [hb_le.2, hX0]
        rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_neg ha_neg, abs_of_neg hv_neg]
        ring
      · have hv_pos : 0 < v := by
          have : 1 ≤ a := by omega
          nlinarith [hb_le.1, hX0]
        rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos ha_pos, abs_of_pos hv_pos]
    set X : ℕ := X₀ + v.natAbs
    have heval : P.eval (X : ℤ) = v * (1 + (a.natAbs : ℤ)) := by
      rw [hP_eq]
      have hX : (X : ℤ) = (X₀ : ℤ) + (v.natAbs : ℤ) := by simp [X]
      rw [hX, mul_add, add_right_comm, show a * (X₀ : ℤ) + b = v from rfl, hsign]
      ring
    refine ⟨X, by omega, ?_, ?_⟩
    · rw [heval]
      exact mul_ne_zero hv_ne (by positivity)
    · intro p hp hdvd
      rw [heval] at hdvd
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpZ.dvd_or_dvd hdvd with h1 | h2
      · have h1N : p ∣ v.natAbs := Int.natCast_dvd.mp h1
        have hle : p ≤ v.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hv_ne) h1N
        omega
      · have h2' : (p : ℤ) ∣ ((1 + a.natAbs : ℕ) : ℤ) := by simpa using h2
        have h2N : p ∣ 1 + a.natAbs := Int.natCast_dvd_natCast.mp h2'
        have hle : p ≤ 1 + a.natAbs := Nat.le_of_dvd (by omega) h2N
        omega
