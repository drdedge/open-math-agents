import OMAStatements.S_mo_41123

theorem OMA.solution : type_of% @OMA.S_mo_41123.main := by
  intro α ι _ E ⟨i₀⟩ hcard hinter
  obtain ⟨a, b, hab, hE0⟩ := Finset.card_eq_two.mp (hcard i₀)
  by_cases ha : ∀ i, a ∈ E i
  · exact Or.inl ⟨a, ha⟩
  by_cases hb : ∀ i, b ∈ E i
  · exact Or.inl ⟨b, hb⟩
  push Not at ha hb
  obtain ⟨i₁, hi₁⟩ := ha
  obtain ⟨i₂, hi₂⟩ := hb
  have hb1 : b ∈ E i₁ := by
    obtain ⟨x, hx⟩ := hinter i₀ i₁
    rw [Finset.mem_inter, hE0] at hx
    rcases Finset.mem_insert.mp hx.1 with rfl | hxb
    · exact (hi₁ hx.2).elim
    · rw [Finset.mem_singleton.mp hxb] at hx
      exact hx.2
  obtain ⟨x1, y1, hxy1, hE1⟩ := Finset.card_eq_two.mp (hcard i₁)
  have hbc : ∃ c : α, c ≠ a ∧ c ≠ b ∧ E i₁ = {b, c} := by
    rw [hE1] at hb1
    rcases Finset.mem_insert.mp hb1 with rfl | hby
    · refine ⟨y1, ?_, hxy1.symm, hE1⟩
      intro hya; subst hya; exact hi₁ (by rw [hE1]; simp)
    · have hyb := Finset.mem_singleton.mp hby
      subst hyb
      refine ⟨x1, ?_, hxy1, ?_⟩
      · intro hxa; subst hxa; exact hi₁ (by rw [hE1]; simp)
      · rw [hE1, Finset.pair_comm]
  obtain ⟨c, hca, hcb, hE1'⟩ := hbc
  have ha2 : a ∈ E i₂ := by
    obtain ⟨x, hx⟩ := hinter i₀ i₂
    rw [Finset.mem_inter, hE0] at hx
    rcases Finset.mem_insert.mp hx.1 with rfl | hxb
    · exact hx.2
    · rw [Finset.mem_singleton.mp hxb] at hx
      exact (hi₂ hx.2).elim
  have hc2 : c ∈ E i₂ := by
    obtain ⟨x, hx⟩ := hinter i₁ i₂
    rw [Finset.mem_inter, hE1'] at hx
    rcases Finset.mem_insert.mp hx.1 with rfl | hxc
    · exact (hi₂ hx.2).elim
    · rw [Finset.mem_singleton.mp hxc] at hx
      exact hx.2
  have hE2' : E i₂ = {a, c} := by
    have hsub : ({a, c} : Finset α) ⊆ E i₂ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxc
      · exact ha2
      · rw [Finset.mem_singleton.mp hxc]; exact hc2
    have hcard2 : ({a, c} : Finset α).card = 2 := Finset.card_pair hca.symm
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, hcard i₂])).symm
  refine Or.inr ⟨a, b, c, fun i => ?_⟩
  have hsub2 : ∀ u v : α, u ≠ v → u ∈ E i → v ∈ E i → u ∈ ({a, b, c} : Finset α) →
      v ∈ ({a, b, c} : Finset α) → E i ⊆ {a, b, c} := by
    intro u v huv hu hv huT hvT
    have hsub : ({u, v} : Finset α) ⊆ E i := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxv
      · exact hu
      · rw [Finset.mem_singleton.mp hxv]; exact hv
    have heq : ({u, v} : Finset α) = E i :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, hcard i])
    rw [← heq]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxv
    · exact huT
    · rw [Finset.mem_singleton.mp hxv]; exact hvT
  obtain ⟨x, hx⟩ := hinter i₀ i
  rw [Finset.mem_inter, hE0] at hx
  rcases Finset.mem_insert.mp hx.1 with hxa | hxb
  · rw [hxa] at hx
    obtain ⟨y, hy⟩ := hinter i₁ i
    rw [Finset.mem_inter, hE1'] at hy
    rcases Finset.mem_insert.mp hy.1 with hyb | hyc
    · rw [hyb] at hy
      exact hsub2 a b hab hx.2 hy.2 (by simp) (by simp)
    · rw [Finset.mem_singleton.mp hyc] at hy
      exact hsub2 a c hca.symm hx.2 hy.2 (by simp) (by simp)
  · rw [Finset.mem_singleton.mp hxb] at hx
    obtain ⟨y, hy⟩ := hinter i₂ i
    rw [Finset.mem_inter, hE2'] at hy
    rcases Finset.mem_insert.mp hy.1 with hya | hyc
    · rw [hya] at hy
      exact hsub2 b a hab.symm hx.2 hy.2 (by simp) (by simp)
    · rw [Finset.mem_singleton.mp hyc] at hy
      exact hsub2 b c hcb.symm hx.2 hy.2 (by simp) (by simp)
