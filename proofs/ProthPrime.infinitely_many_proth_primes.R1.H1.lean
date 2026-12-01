import OMAReductions.R_ProthPrime_infinitely_many_proth_primes_R1

theorem OMA.solution : OMA.R_ProthPrime_infinitely_many_proth_primes_R1.H1 := by
  intro h hfin
  obtain ⟨N, hN⟩ := h ({N : ℕ | ProthPrime.IsProthPrime N}.ncard + 1)
  have hle := Set.ncard_le_ncard (Set.inter_subset_left (t := Set.Iio N)) hfin
  omega
