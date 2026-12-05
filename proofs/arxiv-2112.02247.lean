import OMAStatements.S_arxiv_2112_02247

open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_02247.main := by
  intro a b γ hab hcont hend hsep t ht x y hxy
  by_contra! h
  have hne : x ≠ y := by
    rintro rfl
    exact (lt_irrefl _) h
  have htb : t < b := lt_of_le_of_ne ht.2 fun he => by
    subst t
    rw [hend, hend] at h
    exact (not_lt_of_ge hxy) h
  have hc : ContinuousOn (fun s => γ y s - γ x s) (Icc t b) :=
    ((hcont y).sub (hcont x)).mono (Icc_subset_Icc_left ht.1)
  have hzero : (0 : ℝ) ∈ Icc (γ y t - γ x t) (γ y b - γ x b) := by
    rw [hend, hend]
    exact ⟨sub_nonpos.mpr h.le, sub_nonneg.mpr hxy⟩
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc htb.le hc hzero
  change γ y s - γ x s = 0 at hs0
  have hleft : t < s := lt_of_le_of_ne hs.1 fun he => by
    subst s
    exact h.ne (sub_eq_zero.mp hs0)
  have hright : s < b := lt_of_le_of_ne hs.2 fun he => by
    subst s
    rw [hend, hend] at hs0
    exact hne (sub_eq_zero.mp hs0).symm
  exact hsep x y hne s ⟨ht.1.trans_lt hleft, hright⟩ (sub_eq_zero.mp hs0).symm

