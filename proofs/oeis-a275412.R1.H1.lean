import OMAReductions.R_oeis_a275412_R1

open OMA.S_oeis_a275412

theorem OMA.solution : OMA.R_oeis_a275412_R1.H1 := by
  classical
  constructor
  · intro n _ ha0 m hm
    by_cases hn : ∃ k : ℕ, 0 < k ∧ Nat.totient (k * n) = Nat.totient (k * n + 1)
    · exfalso
      simp only [a, leastK, dif_pos hn] at ha0
      have hpos : 0 < Nat.find hn := (Nat.find_spec hn).1
      omega
    · have hmn : ¬ ∃ k : ℕ, 0 < k ∧ Nat.totient (k * (m * n)) = Nat.totient (k * (m * n) + 1) := by
        rintro ⟨k, hk, heq⟩
        exact hn ⟨k * m, Nat.mul_pos hk hm, by simpa [Nat.mul_assoc] using heq⟩
      simp only [a, leastK, dif_neg hmn]
  · intro n _ c hc hdvd
    by_cases hn : ∃ k : ℕ, 0 < k ∧ Nat.totient (k * n) = Nat.totient (k * n + 1)
    · simp only [a, leastK, dif_pos hn] at hdvd ⊢
      obtain ⟨j, hj⟩ := hdvd
      have hspec := Nat.find_spec hn
      have hj_pos : 0 < j := by
        rcases Nat.eq_zero_or_pos j with rfl | hpos
        · rw [mul_zero] at hj; have := hspec.1; omega
        · exact hpos
      have hcn : ∃ k : ℕ, 0 < k ∧ Nat.totient (k * (c * n)) = Nat.totient (k * (c * n) + 1) := by
        refine ⟨j, hj_pos, ?_⟩
        have heq := hspec.2
        rw [hj] at heq
        simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using heq
      rw [dif_pos hcn, hj, Nat.mul_div_cancel_left j hc]
      apply le_antisymm
      · apply Nat.find_min' hcn
        refine ⟨hj_pos, ?_⟩
        have heq := hspec.2
        rw [hj] at heq
        simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using heq
      · by_contra hlt
        push Not at hlt
        have hspec' := Nat.find_spec hcn
        have hmin := Nat.find_min' hn (m := Nat.find hcn * c) ⟨Nat.mul_pos hspec'.1 hc, by
          simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hspec'.2⟩
        have hmul : Nat.find hcn * c < j * c := Nat.mul_lt_mul_of_pos_right hlt hc
        rw [hj, Nat.mul_comm c j] at hmin
        omega
    · have hcn : ¬ ∃ k : ℕ, 0 < k ∧ Nat.totient (k * (c * n)) = Nat.totient (k * (c * n) + 1) := by
        rintro ⟨k, hk, heq⟩
        exact hn ⟨k * c, Nat.mul_pos hk hc, by simpa [Nat.mul_assoc] using heq⟩
      simp only [a, leastK, dif_neg hn, dif_neg hcn, Nat.zero_div]
