import OMAStatements.S_mo_325199

open Set

theorem OMA.solution : type_of% @OMA.S_mo_325199.main := by
  intro n f hconv _hlsc _hnonneg
  constructor
  · intro hnc c x hx
    change f x = c at hx
    refine ⟨le_of_eq hx, ?_⟩
    intro u hu v hv hmem
    change f u ≤ c at hu
    change f v ≤ c at hv
    by_contra hne
    have huv : u ≠ v := fun h => hne (by
      subst h
      rw [openSegment_same] at hmem
      exact hmem.symm)
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hmem
    have hfx_le : f x ≤ a * f u + b * f v := by
      rw [← hcomb]
      simpa [smul_eq_mul] using hconv.2 (mem_univ u) (mem_univ v) ha.le hb.le hab
    have hfu : f u = c := by
      by_contra hne_u
      have hlt : f u < c := lt_of_le_of_ne hu hne_u
      have h1 : a * f u < a * c := mul_lt_mul_of_pos_left hlt ha
      have h2 : b * f v ≤ b * c := mul_le_mul_of_nonneg_left hv hb.le
      have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      linarith
    have hfv : f v = c := by
      by_contra hne_v
      have hlt : f v < c := lt_of_le_of_ne hv hne_v
      have h1 : a * f u = a * c := by rw [hfu]
      have h2 : b * f v < b * c := mul_lt_mul_of_pos_left hlt hb
      have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      linarith
    apply hnc u v huv
    intro z hz
    obtain ⟨s, t, hs, ht, hst, hzcomb⟩ := hz
    have hfz_le : f z ≤ c := by
      rw [← hzcomb]
      have h1 := hconv.2 (mem_univ u) (mem_univ v) hs ht hst
      simp only [smul_eq_mul, hfu, hfv] at h1
      have h2 : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
      linarith
    have hfz_ge : c ≤ f z := by
      by_cases hle : a ≤ s
      · have hs_pos : 0 < s := lt_of_lt_of_le ha hle
        have hcomb_x : (a / s) • z + ((s - a) / s) • v = x := by
          rw [← hzcomb, ← hcomb, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
          congr 1
          · congr 1; field_simp
          · congr 1
            have ht_eq : t = 1 - s := by linarith
            have hb_eq : b = 1 - a := by linarith
            rw [ht_eq, hb_eq]
            field_simp
            ring
        have hsum1 : a / s + (s - a) / s = 1 := by field_simp; ring
        have h1 := hconv.2 (mem_univ z) (mem_univ v) (div_nonneg ha.le hs_pos.le)
          (div_nonneg (show 0 ≤ s - a by linarith) hs_pos.le) hsum1
        rw [hcomb_x, hx, hfv] at h1
        simp only [smul_eq_mul] at h1
        have hpos : 0 < a / s := div_pos ha hs_pos
        by_contra hlt
        push Not at hlt
        have h2 : (a / s) * f z < (a / s) * c := mul_lt_mul_of_pos_left hlt hpos
        have h3 : (a / s) * c + ((s - a) / s) * c = c := by rw [← add_mul, hsum1, one_mul]
        linarith
      · have hlt_b : b < t := by linarith
        have ht_pos : 0 < t := lt_trans hb hlt_b
        have hcomb_x : (b / t) • z + ((t - b) / t) • u = x := by
          rw [← hzcomb, ← hcomb, smul_add, smul_smul, smul_smul, add_comm ((b / t * s) • u),
              add_assoc, ← add_smul, add_comm ((b / t * t) • v)]
          congr 1
          · congr 1
            have hs_eq : s = 1 - t := by linarith
            have ha_eq : a = 1 - b := by linarith
            rw [hs_eq, ha_eq]
            field_simp
            ring
          · congr 1; field_simp
        have hsum1 : b / t + (t - b) / t = 1 := by field_simp; ring
        have h1 := hconv.2 (mem_univ z) (mem_univ u) (div_nonneg hb.le ht_pos.le)
          (div_nonneg (show 0 ≤ t - b by linarith) ht_pos.le) hsum1
        rw [hcomb_x, hx, hfu] at h1
        simp only [smul_eq_mul] at h1
        have hpos : 0 < b / t := div_pos hb ht_pos
        by_contra hlt
        push Not at hlt
        have h2 : (b / t) * f z < (b / t) * c := mul_lt_mul_of_pos_left hlt hpos
        have h3 : (b / t) * c + ((t - b) / t) * c = c := by rw [← add_mul, hsum1, one_mul]
        linarith
    linarith
  · intro hext x y hxy hconst
    let m := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
    have hm_open : m ∈ openSegment ℝ x y := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hm_seg : m ∈ segment ℝ x y := openSegment_subset_segment ℝ x y hm_open
    have hfm : f m = f x := hconst m hm_seg
    have hfy : f y = f x := hconst y (right_mem_segment ℝ x y)
    have hme : m ∈ extremePoints ℝ {z | f z ≤ f x} := hext (f x) hfm
    have hxeq : x = m := hme.2 (le_refl (f x)) (le_of_eq hfy) hm_open
    have hsub : (1 / 2 : ℝ) • (x - y) = 0 := by
      rw [smul_sub]
      have h1 : x = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := hxeq
      have h2 : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by
        rw [← add_smul]; norm_num; exact h1
      exact sub_eq_zero.mpr (add_left_cancel h2)
    have hxy0 : x - y = 0 := (smul_eq_zero.mp hsub).resolve_left (by norm_num)
    exact hxy (sub_eq_zero.mp hxy0)
