import OMAReductions.R_oeis_a391282_R1

open OMA.S_oeis_a391282 OMA.R_oeis_a391282_R1

private lemma rad_mul_rad (m : ℕ) (hm : m ≠ 0) : rad (m * rad m) = rad m := by
  have hr_pos : 0 < rad m := rad_pos m
  have hr_dvd : rad m ∣ m := Nat.prod_primeFactors_dvd m
  have hpf : (m * rad m).primeFactors = m.primeFactors := by
    rw [Nat.primeFactors_mul hm hr_pos.ne']
    ext p
    simp only [Finset.mem_union, or_iff_left_iff_imp]
    intro hp
    exact Nat.primeFactors_mono hr_dvd hm hp
  change ∏ p ∈ (m * rad m).primeFactors, p = ∏ p ∈ m.primeFactors, p
  rw [hpf]

theorem OMA.solution : OMA.R_oeis_a391282_R1.H1 := by
  intro m hm
  set r := rad m
  have hr_pos : 0 < r := rad_pos m
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr_dvd : r ∣ m := Nat.prod_primeFactors_dvd m
  have hrad_mr : rad (m * r) = r := rad_mul_rad m hm
  unfold eSemiproperSigma
  rw [Finset.sum_mul]
  refine (Finset.sum_bij (fun d _ => d * r) ?_ ?_ ?_ ?_).symm
  · intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    rcases hd with ⟨⟨hdm, _⟩, hgcd⟩
    refine ⟨⟨Nat.mul_dvd_mul_right hdm r, Nat.mul_ne_zero hm hr_ne⟩, ?_, ?_⟩
    · rw [hrad_mr]
      have hd_ne : d ≠ 0 := fun h0 => hm (by rw [h0, zero_dvd_iff] at hdm; exact hdm)
      have hpf : (d * r).primeFactors = m.primeFactors := by
        rw [Nat.primeFactors_mul hd_ne hr_ne]
        have hr_pf : r.primeFactors = m.primeFactors := by
          simp only [r, rad, Nat.primeFactors_prod_primeFactors]
        rw [hr_pf]
        ext p
        simp only [Finset.mem_union, or_iff_right_iff_imp]
        exact fun hp => Nat.primeFactors_mono hdm hm hp
      change ∏ p ∈ (d * r).primeFactors, p = ∏ p ∈ m.primeFactors, p
      rw [hpf]
    · rw [hrad_mr, Nat.mul_div_cancel d hr_pos, Nat.mul_div_mul_right m d hr_pos]
      exact hgcd
  · intro d₁ _ d₂ _ h
    exact Nat.eq_of_mul_eq_mul_right hr_pos h
  · intro e he
    rw [Finset.mem_filter, Nat.mem_divisors] at he
    rcases he with ⟨⟨hemr, _⟩, hrad_e, hgcd_e⟩
    rw [hrad_mr] at hrad_e hgcd_e
    have hr_dvd_e : r ∣ e := by
      rw [← hrad_e]
      exact Nat.prod_primeFactors_dvd e
    refine ⟨e / r, ?_, Nat.div_mul_cancel hr_dvd_e⟩
    rw [Finset.mem_filter, Nat.mem_divisors]
    have hmul_eq : e / r * r = e := Nat.div_mul_cancel hr_dvd_e
    have hd_dvd_m : e / r ∣ m := by
      rw [← hmul_eq] at hemr
      exact (mul_dvd_mul_iff_right hr_ne).mp hemr
    refine ⟨⟨hd_dvd_m, hm⟩, ?_⟩
    have hq_eq : m / (e / r) = (m * r) / e := by
      rw [← Nat.mul_div_mul_right m (e / r) hr_pos, hmul_eq]
    rw [hq_eq]
    exact hgcd_e
  · intro _ _; rfl
