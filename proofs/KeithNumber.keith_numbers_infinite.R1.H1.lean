import OMAReductions.R_KeithNumber_keith_numbers_infinite_R1

theorem OMA.solution : OMA.R_KeithNumber_keith_numbers_infinite_R1.H1 := by
  intro h hfin
  obtain ⟨N, hN⟩ := h ({N : ℕ | KeithNumber.IsKeithNumber N}.ncard + 1)
  have hle := Set.ncard_le_ncard (Set.inter_subset_left (t := Set.Iio N)) hfin
  omega
