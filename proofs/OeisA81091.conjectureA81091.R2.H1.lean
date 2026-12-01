import OMAReductions.R_OeisA81091_conjectureA81091_R2

private lemma infinite_of_ncard_inter_Iio {S : Set ℕ}
    (h : ∀ m : ℕ, ∃ N : ℕ, m ≤ (S ∩ Set.Iio N).ncard) : S.Infinite := by
  intro hfin
  obtain ⟨N, hN⟩ := h (S.ncard + 1)
  have hle : (S ∩ Set.Iio N).ncard ≤ S.ncard := Set.ncard_le_ncard Set.inter_subset_left hfin
  omega

theorem OMA.solution : OMA.R_OeisA81091_conjectureA81091_R2.H1 :=
  fun h => infinite_of_ncard_inter_Iio h
