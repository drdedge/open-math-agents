import OMAReductions.R_Erdos950_erdos_950_parts_ii_R2

open Filter

theorem OMA.solution : OMA.R_Erdos950_erdos_950_parts_ii_R2.H1 := by
  intro h
  set L : EReal := atTop.limsup (fun n : ℕ ↦ (Erdos950.f n : EReal))
  have hle_L : ∀ M : ℕ, ((M : ℝ) : EReal) ≤ L := by
    intro M
    refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hq⟩ := h M N
    refine ⟨n, hn, ?_⟩
    have hR : (M : ℝ) ≤ Erdos950.f n := by
      have hcast : ((M : ℚ) : ℝ) ≤ ((∑ p ∈ (Finset.range n).filter Prime, (1 : ℚ) / ((n : ℚ) - p) : ℚ) : ℝ) := by
        exact_mod_cast hq
      simpa [Erdos950.f] using hcast
    exact_mod_cast hR
  by_contra hne
  have hlt : L < ⊤ := lt_top_iff_ne_top.mpr hne
  cases hL : L with
  | top => exact hne hL
  | bot =>
    have h0 := hle_L 0
    rw [hL] at h0
    exact not_le_of_gt (EReal.bot_lt_coe ((0 : ℕ) : ℝ)) h0
  | coe x =>
    obtain ⟨M, hM⟩ := exists_nat_gt x
    have hle := hle_L M
    rw [hL] at hle
    have hxM : (M : ℝ) ≤ x := EReal.coe_le_coe_iff.mp hle
    linarith
