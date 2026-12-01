import OMAReductions.R_FactorialPrime_infinitely_many_factorial_primes_R1

theorem OMA.solution : OMA.R_FactorialPrime_infinitely_many_factorial_primes_R1.H1 := by
  intro h hfin
  obtain ⟨N, hN⟩ := h ({p : ℕ | FactorialPrime.IsFactorialPrime p}.ncard + 1)
  have hle := Set.ncard_le_ncard (Set.inter_subset_left (t := Set.Iio N)) hfin
  omega
