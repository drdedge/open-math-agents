import OMAReductions.R_EuclidNumbers_infinite_prime_euclid_numbers_R2

theorem OMA.solution : OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R2.H1 := by
  intro h hfin
  obtain ⟨N, hN⟩ := h ({n : ℕ | (EuclidNumbers.Euclid n).Prime}.ncard + 1)
  have hle := Set.ncard_le_ncard (Set.inter_subset_left (t := Set.Iio N)) hfin
  omega
