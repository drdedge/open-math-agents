import OMAStatements.S_mo_510869

theorem OMA.solution : type_of% @OMA.S_mo_510869.main := by
  refine ⟨(-2 : ℚ), (2 : ℚ), (-1 : ℚ), by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · exact ⟨2, by norm_num⟩
  · rintro ⟨r, hr⟩
    nlinarith [sq_nonneg r]
  · rintro ⟨r, hr⟩
    have hsq : r ^ 2 = 2 := by rw [sq]; exact hr.symm
    have hnum : (r.num : ℤ) ^ 2 = 2 * (r.den : ℤ) ^ 2 := by
      have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      have hq : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
        have hrat : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
        calc (r.num : ℚ) ^ 2 = (r * (r.den : ℚ)) ^ 2 := by rw [hrat]
          _ = r ^ 2 * (r.den : ℚ) ^ 2 := by ring
          _ = 2 * (r.den : ℚ) ^ 2 := by rw [hsq]
      exact_mod_cast hq
    have h2num : (2 : ℤ) ∣ r.num := by
      have h2sq : (2 : ℤ) ∣ r.num ^ 2 := ⟨(r.den : ℤ) ^ 2, hnum⟩
      exact Int.prime_two.dvd_or_dvd (by simpa [sq] using h2sq) |>.elim id id
    obtain ⟨k, hk⟩ := h2num
    have hden2 : (2 : ℤ) ∣ (r.den : ℤ) := by
      have h2sq : (2 : ℤ) ∣ (r.den : ℤ) ^ 2 := ⟨k ^ 2, by rw [hk] at hnum; linarith⟩
      exact Int.prime_two.dvd_or_dvd (by simpa [sq] using h2sq) |>.elim id id
    have h2nat_num : 2 ∣ r.num.natAbs := Int.natCast_dvd.mp ⟨k, hk⟩
    have h2nat_den : 2 ∣ r.den := Int.natCast_dvd_natCast.mp hden2
    have hcop := r.reduced
    have h2gcd : 2 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd h2nat_num h2nat_den
    rw [hcop] at h2gcd
    omega
  · rintro ⟨r, hr⟩
    nlinarith [sq_nonneg r]
