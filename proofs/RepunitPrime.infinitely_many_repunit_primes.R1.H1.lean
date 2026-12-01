import OMAReductions.R_RepunitPrime_infinitely_many_repunit_primes_R1

theorem OMA.solution : OMA.R_RepunitPrime_infinitely_many_repunit_primes_R1.H1 := by
  intro h hfin
  obtain ⟨N, hN⟩ := h ({n : ℕ | (RepunitPrime.repunit10 n).Prime}.ncard + 1)
  have hle := Set.ncard_le_ncard (Set.inter_subset_left (t := Set.Iio N)) hfin
  omega
