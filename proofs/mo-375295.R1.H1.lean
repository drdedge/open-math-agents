import OMAReductions.R_mo_375295_R1

theorem OMA.solution : OMA.R_mo_375295_R1.H1 := by
  rintro c d hd ⟨u, v, hv, hu, hvl⟩
  have hvu : v < u := by
    by_contra hle
    push Not at hle
    have : u ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  have hsum_even : 2 ∣ u + v := by
    have hdiff : u ^ 2 - v ^ 2 = 2 * d := by omega
    have hpar : (u + v) * (u - v) = 2 * d := by
      have h1 : (u + v) * (u - v) = u ^ 2 - v ^ 2 := by
        have := Nat.sq_sub_sq u v
        linarith
      omega
    have h2 : 2 ∣ (u + v) * (u - v) := ⟨d, hpar⟩
    rcases Nat.prime_two.dvd_mul.mp h2 with h | h
    · exact h
    · obtain ⟨q, hq⟩ := h
      exact ⟨q + v, by omega⟩
  let a := (u - v) / 2
  let b := (u + v) / 2
  have ha2 : 2 * a + v = u := by
    obtain ⟨q, hq⟩ := hsum_even
    dsimp only [a]; omega
  have hb2 : 2 * b = u + v := by
    obtain ⟨q, hq⟩ := hsum_even
    dsimp only [b]; omega
  refine ⟨a, b, ⟨by omega, by omega, ?_⟩, ?_⟩
  · nlinarith
  · nlinarith
