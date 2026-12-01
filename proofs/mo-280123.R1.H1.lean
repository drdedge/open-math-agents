import OMAReductions.R_mo_280123_R1

theorem OMA.solution : OMA.R_mo_280123_R1.H1 := by
  rintro m n k hm hn ⟨a, b, ha, hb, hab, hprime, hgt2⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd k (m + n)
  have hdk : d ∣ k := Nat.gcd_dvd_left k (m + n)
  have hdmn : d ∣ m + n := Nat.gcd_dvd_right k (m + n)
  have hdp_int : (d : ℤ) ∣ ((m * a ^ 2 + n * b ^ 2 : ℕ) : ℤ) := by
    have hdkZ : (d : ℤ) ∣ (a : ℤ) + (b : ℤ) := by
      have : (d : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.mpr hdk
      simpa [← hab] using this
    have hdmnZ : (d : ℤ) ∣ (m : ℤ) + (n : ℤ) := by
      simpa using Int.natCast_dvd_natCast.mpr hdmn
    have hid :
        ((m * a ^ 2 + n * b ^ 2 : ℕ) : ℤ) =
          ((m : ℤ) + (n : ℤ)) * (a : ℤ) ^ 2 + (n : ℤ) * ((b : ℤ) - (a : ℤ)) * ((a : ℤ) + (b : ℤ)) := by
      push_cast; ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_left hdmnZ _) (dvd_mul_of_dvd_right hdkZ _)
  have hdp : d ∣ m * a ^ 2 + n * b ^ 2 := Int.natCast_dvd_natCast.mp hdp_int
  have hd_lt : d < m * a ^ 2 + n * b ^ 2 := by
    have hle_k : d ≤ a + b := by rw [hab]; exact Nat.le_of_dvd (by omega) hdk
    have hle_mn : d ≤ m + n := Nat.le_of_dvd (by omega) hdmn
    by_cases ha1 : a = 1
    · by_cases hb1 : b = 1
      · subst ha1 hb1; omega
      · have hb2 : 2 ≤ b := by omega
        have hb4 : 4 ≤ b ^ 2 := by nlinarith
        have hge : m + 4 * n ≤ m * 1 ^ 2 + n * b ^ 2 := by nlinarith
        subst ha1; omega
    · have ha2 : 2 ≤ a := by omega
      have ha4 : 4 ≤ a ^ 2 := by nlinarith
      have hb1 : 1 ≤ b ^ 2 := by nlinarith
      have hge : 4 * m + n ≤ m * a ^ 2 + n * b ^ 2 := by nlinarith
      omega
  rcases hprime.eq_one_or_self_of_dvd d hdp with h1 | hself
  · exact h1
  · omega
