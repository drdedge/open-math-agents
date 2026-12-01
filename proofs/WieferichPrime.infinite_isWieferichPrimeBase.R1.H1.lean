import OMAReductions.R_WieferichPrime_infinite_isWieferichPrimeBase_R1

theorem OMA.solution : OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R1.H1 := by
  intro h a hfin
  obtain ⟨N, hN⟩ := h a ({p : ℕ | IsWieferichPrimeBase a p}.ncard + 1)
  have hle := Set.ncard_le_ncard (Set.inter_subset_left (t := Set.Iio N)) hfin
  omega
