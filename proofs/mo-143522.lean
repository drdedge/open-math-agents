import OMAStatements.S_mo_143522
import Mathlib

lemma OMA_mo143522_natAbs (z : ℂ) (k : ℤ) (hk : z ^ k = 1) : z ^ k.natAbs = 1 := by
  rcases Int.natAbs_eq k with h1 | h1
  · rw [← zpow_natCast, ← h1]; exact hk
  · have h2 : z ^ (-(k.natAbs : ℤ)) = 1 := by rw [← h1]; exact hk
    rw [zpow_neg, inv_eq_one, zpow_natCast] at h2
    exact h2

open OMA.S_mo_143522 in
theorem OMA.solution : type_of% @OMA.S_mo_143522.main := by
  refine ⟨?_, ?_⟩
  · intro n q hq
    have hd : 0 < ∏ i, (q i).den := Finset.prod_pos (fun i _ => (q i).den_pos)
    generalize hdd : ∏ i, (q i).den = d at hd
    have hex : ∀ i, ∃ a : ℤ, (a : ℚ) = (d : ℚ) * q i := by
      intro i
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
      rw [hdd] at hc
      refine ⟨c * (q i).num, ?_⟩
      have h1 : (d : ℚ) = (q i).den * c := by exact_mod_cast hc
      have h2 := Rat.mul_den_eq_num (q i)
      push_cast
      rw [h1]
      linear_combination (-(c : ℚ)) * h2
    choose a ha using hex
    have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have ha0 : ∀ i, a i ≠ 0 := by
      intro i h0
      have h1 := ha i
      rw [h0] at h1
      simp only [Int.cast_zero] at h1
      exact mul_ne_zero hdQ (hq i) h1.symm
    have haC0 : ∀ i, (a i : ℂ) ≠ 0 := fun i => Int.cast_ne_zero.mpr (ha0 i)
    have hac : ∀ i, (((q i : ℝ)) : ℂ) = (a i : ℂ) / d := by
      intro i
      have h1 : (((a i : ℚ)) : ℂ) = (((d : ℚ) * q i : ℚ) : ℂ) := by rw [ha i]
      push_cast at h1
      rw [Complex.ofReal_ratCast, h1]
      field_simp
    refine ⟨d, a, hd, ?_, ?_, ?_, ?_⟩
    · intro i
      refine ⟨?_, ha0 i⟩
      have h1 : (((a i : ℚ)) : ℝ) = (((d : ℚ) * q i : ℚ) : ℝ) := by rw [ha i]
      push_cast at h1
      exact h1
    · intro x y
      constructor
      · rintro ⟨t, ht⟩
        refine ⟨Complex.exp (t / d), Complex.exp_ne_zero _, fun i => ?_⟩
        have h1 : ((q i : ℝ) : ℂ) * t = (a i : ℂ) * (t / d) := by
          rw [hac i]; field_simp
        rw [ht i, h1, Complex.exp_int_mul]
      · rintro ⟨z, hz, h⟩
        refine ⟨d * Complex.log z, fun i => ?_⟩
        have h1 : ((q i : ℝ) : ℂ) * (d * Complex.log z) = (a i : ℂ) * Complex.log z := by
          rw [hac i]; field_simp
        rw [h i, h1, Complex.exp_int_mul, Complex.exp_log hz]
    · intro j x hx
      have hmem : Complex.exp (-Complex.log (x j) / a j) ^ a j * x j = 1 := by
        have h1 : (a j : ℂ) * (-Complex.log (x j) / a j) = -Complex.log (x j) := by
          have := haC0 j
          field_simp
        rw [← Complex.exp_int_mul, h1, Complex.exp_neg, Complex.exp_log hx, inv_mul_cancel₀ hx]
      exact ⟨(Subtype.mk (fun i => Complex.exp (-Complex.log (x j) / a j) ^ a i * x i) hmem :
          {x : Fin n → ℂ // x j = 1}),
        Complex.exp (-Complex.log (x j) / a j), Complex.exp_ne_zero _, fun i => rfl⟩
    · intro j x y
      have hx : x.val j = 1 := x.property
      have hy : y.val j = 1 := y.property
      constructor
      · rintro ⟨z, hz, h⟩
        refine ⟨z, ?_, h⟩
        have h1 := h j
        rw [hx, hy, mul_one] at h1
        exact OMA_mo143522_natAbs z (a j) h1.symm
      · rintro ⟨z, hz, h⟩
        refine ⟨z, ?_, h⟩
        intro h0
        rw [h0, zero_pow (Int.natAbs_ne_zero.mpr (ha0 j))] at hz
        exact zero_ne_one hz
  · intro n w
    constructor
    · intro h
      have hex : ∀ i, ∃ a : ℤ, w i = (a : ℝ) := by
        intro i
        have h1 := h (2 * Real.pi * Complex.I) 0
          (by rw [Complex.exp_two_pi_mul_I, Complex.exp_zero]) i
        rw [mul_zero, Complex.exp_zero] at h1
        obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
        refine ⟨m, ?_⟩
        have h2 : (w i : ℂ) = m := mul_right_cancel₀ Complex.two_pi_I_ne_zero hm
        exact_mod_cast h2
      choose a ha using hex
      exact ⟨a, ha⟩
    · rintro ⟨a, ha⟩ s t hst i
      rw [ha i, Complex.ofReal_intCast, Complex.exp_int_mul, Complex.exp_int_mul, hst]
