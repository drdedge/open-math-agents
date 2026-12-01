import OMAReductions.R_wp_ryser_s_conjecture_R2

theorem OMA.solution : OMA.R_wp_ryser_s_conjecture_R2.H1 := by
  intro r hr V _ _ part H hcard hpart
  by_cases hH : H = ∅
  · subst hH
    exact ⟨∅, by simp, ∅, Finset.empty_subset _, by simp, by simp⟩
  · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hH
    have hex : ∀ e ∈ H, ∃ v : V, v ∈ e ∧ part v = ⟨0, by omega⟩ := fun e he =>
      let ⟨v, hv, _⟩ := hpart e he ⟨0, by omega⟩
      ⟨v, hv⟩
    let T : Finset V := H.attach.image fun e => Classical.choose (hex e.1 e.2)
    refine ⟨T, ?_, {e₀}, Finset.singleton_subset_iff.mpr he₀, ?_, ?_⟩
    · intro e he
      refine ⟨Classical.choose (hex e he), Finset.mem_inter.mpr ⟨(Classical.choose_spec (hex e he)).1, ?_⟩⟩
      exact Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩
    · intro e he f hf hne
      simp only [Finset.mem_singleton] at he hf
      exact absurd (he.trans hf.symm) hne
    · rw [Finset.card_singleton, mul_one]
      calc T.card ≤ H.attach.card := Finset.card_image_le
        _ = H.card := Finset.card_attach
        _ ≤ r - 1 := hcard
