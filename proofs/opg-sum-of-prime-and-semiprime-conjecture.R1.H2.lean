import OMAReductions.R_opg_sum_of_prime_and_semiprime_conjecture_R1

/-! Proof of opg-sum-of-prime-and-semiprime-conjecture.R1.H2.
Drops the ordering constraint `p ≤ s` from the stronger hypothesis. -/

theorem OMA.solution : OMA.R_opg_sum_of_prime_and_semiprime_conjecture_R1.H2 := by
  intro h n hn he
  rcases h n hn he with ⟨p, s, hp, hpo, hs, hso, hsum, _⟩
  exact ⟨p, s, hp, hpo, hs, hso, hsum⟩
