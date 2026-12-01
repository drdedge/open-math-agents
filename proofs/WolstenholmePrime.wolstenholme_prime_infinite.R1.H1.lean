import OMAReductions.R_WolstenholmePrime_wolstenholme_prime_infinite_R1

theorem OMA.solution : OMA.R_WolstenholmePrime_wolstenholme_prime_infinite_R1.H1 := by
  intro h hfin
  obtain ⟨N, hN⟩ := h ({p : ℕ | WolstenholmePrime.IsWolstenholmePrime p}.ncard + 1)
  have hle := Set.ncard_le_ncard (Set.inter_subset_left (t := Set.Iio N)) hfin
  omega
