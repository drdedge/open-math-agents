import OMAStatements.S_arxiv_2407_16358

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_16358.main := by
  intro G
  constructor
  · rintro ⟨v, hv, h⟩ g hg
    obtain ⟨r, hr⟩ := h g hg
    have hcast : (g : ℂ) = (r : ℂ) := mul_right_cancel₀ hv hr
    have hnorm : |r| = 1 := by
      simpa [hcast, Complex.norm_real, Real.norm_eq_abs] using Circle.norm_coe g
    rcases abs_eq_abs.mp (hnorm.trans (abs_one : |(1 : ℝ)| = 1).symm) with h | h
    · exact Or.inl (Circle.coe_injective (by simpa [h] using hcast))
    · exact Or.inr (Circle.coe_injective (by simpa [h] using hcast))
  · intro h
    refine ⟨1, one_ne_zero, ?_⟩
    intro g hg
    rcases h g hg with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
