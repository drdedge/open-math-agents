import OMAReductions.R_WilsonPrime_infinitely_many_wilson_primes_R1

theorem OMA.solution : OMA.R_WilsonPrime_infinitely_many_wilson_primes_R1.H1 := by
  intro h hfin
  obtain ⟨N, hN⟩ := h ({p : ℕ | WilsonPrime.IsWilsonPrime p}.ncard + 1)
  have hle := Set.ncard_le_ncard (Set.inter_subset_left (t := Set.Iio N)) hfin
  omega
