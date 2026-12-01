import OMAReductions.R_oeis_a271983_R1

theorem OMA.solution : OMA.R_oeis_a271983_R1.H1 := by
  intro n m hnm htot hall h4
  have hn0 : n ≠ 0 := by
    rintro rfl
    have hm0 : Nat.totient m = 0 := by simpa using htot.symm
    exact hnm (Nat.totient_eq_zero.mp hm0).symm
  have hm0 : m ≠ 0 := by
    rintro rfl
    have : Nat.totient n = 0 := by simpa using htot
    exact hnm (Nat.totient_eq_zero.mp this)
  have hstep : ∀ x y : ℕ, x ≠ y → x ≠ 0 → Nat.totient x = Nat.totient y →
      (∀ k, Nat.totient k = Nat.totient x → k = x ∨ k = y) → x % 4 ≠ 0 →
      (Odd x ∧ Even y) ∨ (Even x ∧ Odd y) := by
    intro x y hxy hx0 _hxy_tot hxy_all hx4
    by_cases hx_odd : x % 2 = 1
    · have hcop : Nat.Coprime 2 x := by
        rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr hx_odd
      have h2x : Nat.totient (2 * x) = Nat.totient x := by
        rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
      rcases hxy_all (2 * x) h2x with h | h
      · omega
      · left; exact ⟨Nat.odd_iff.mpr hx_odd, ⟨x, by omega⟩⟩
    · have hx2 : x % 4 = 2 := by omega
      have hd_odd : (x / 2) % 2 = 1 := by omega
      have hcop : Nat.Coprime 2 (x / 2) := by
        rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr hd_odd
      have hhalf : Nat.totient (x / 2) = Nat.totient x := by
        have hx_eq : x = 2 * (x / 2) := by omega
        conv_rhs => rw [hx_eq, Nat.totient_mul hcop, Nat.totient_two, one_mul]
      rcases hxy_all (x / 2) hhalf with h | h
      · omega
      · right; exact ⟨⟨x / 2, by omega⟩, by rw [← h]; exact Nat.odd_iff.mpr hd_odd⟩
  rcases h4 with hn4 | hm4
  · exact hstep n m hnm hn0 htot hall hn4
  · have hall' : ∀ k, Nat.totient k = Nat.totient m → k = m ∨ k = n := fun k hk =>
      (hall k (hk.trans htot.symm)).symm
    rcases hstep m n hnm.symm hm0 htot.symm hall' hm4 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
