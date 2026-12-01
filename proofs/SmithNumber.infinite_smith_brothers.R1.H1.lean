import OMAReductions.R_SmithNumber_infinite_smith_brothers_R1

theorem OMA.solution : OMA.R_SmithNumber_infinite_smith_brothers_R1.H1 := by
  intro h hfin
  obtain ⟨N, hN⟩ := h ({n : ℕ | SmithNumber.IsSmithNumber 10 n ∧ SmithNumber.IsSmithNumber 10 (n + 1)}.ncard + 1)
  have hle := Set.ncard_le_ncard (Set.inter_subset_left (t := Set.Iio N)) hfin
  omega
