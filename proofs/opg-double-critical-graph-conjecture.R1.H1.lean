import OMAReductions.R_opg_double_critical_graph_conjecture_R1

open OMA.S_opg_double_critical_graph_conjecture SimpleGraph

private lemma no_adj_of_chi_eq_one {W : Type} (H : SimpleGraph W)
    (h1 : H.chromaticNumber = 1) : ∀ x y : W, ¬ H.Adj x y := by
  intro x y hxy
  have hcol : H.Colorable 1 := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable, h1]
    exact le_rfl
  obtain ⟨c⟩ := hcol
  have hne : c x ≠ c y := c.valid hxy
  exact hne (Subsingleton.elim (c x) (c y))

theorem OMA.solution : OMA.R_opg_double_critical_graph_conjecture_R1.H1 := by
  intro V _ G hd hchi3
  classical
  have hedge : ∃ u v : V, G.Adj u v := by
    by_contra hnone
    push Not at hnone
    have hcol : G.Colorable 1 :=
      ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1)) (fun {a b} hab => absurd hab (hnone a b))⟩
    have hle : G.chromaticNumber ≤ 1 := SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol
    rw [hchi3] at hle
    norm_num at hle
  obtain ⟨u, v, huv⟩ := hedge
  have hchi_del : ∀ a b : V, G.Adj a b → (G.induce ({a, b} : Set V)ᶜ).chromaticNumber = 1 := by
    intro a b hab
    have h := hd.2 a b hab
    rw [hchi3] at h
    have hfin : (G.induce ({a, b} : Set V)ᶜ).chromaticNumber ≠ ⊤ := by
      intro htop; rw [htop] at h; simp at h
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
    rw [← hm] at h ⊢
    have h3 : m + 2 = 3 := by exact_mod_cast h
    have hm1 : m = 1 := by omega
    rw [hm1]; rfl
  have hind : ∀ a b : V, G.Adj a b →
      ∀ x y : V, x ≠ a → x ≠ b → y ≠ a → y ≠ b → ¬ G.Adj x y := by
    intro a b hab x y hxa hxb hya hyb hxy
    have h1 := hchi_del a b hab
    have hx : x ∈ ({a, b} : Set V)ᶜ := by simp [hxa, hxb]
    have hy : y ∈ ({a, b} : Set V)ᶜ := by simp [hya, hyb]
    exact no_adj_of_chi_eq_one _ h1 ⟨x, hx⟩ ⟨y, hy⟩ hxy
  -- There must exist w ∉ {u, v} adjacent to BOTH u and v, otherwise G is 2-colorable
  have htri : ∃ w : V, w ≠ u ∧ w ≠ v ∧ G.Adj u w ∧ G.Adj v w := by
    by_contra hno
    push Not at hno
    let col : V → Fin 2 := fun x =>
      if x = u then 0
      else if x = v then 1
      else if G.Adj u x then 1 else 0
    have hvalid : ∀ {a b : V}, G.Adj a b → col a ≠ col b := by
      intro a b hab
      have hne_uv : u ≠ v := G.ne_of_adj huv
      by_cases hau : a = u
      · rw [hau] at hab ⊢
        have hbu : b ≠ u := (G.ne_of_adj hab).symm
        by_cases hbv : b = v
        · rw [hbv]; simp [col, hne_uv.symm]
        · simp [col, hbu, hbv, hab]
      · by_cases hav : a = v
        · rw [hav] at hab ⊢
          by_cases hbu : b = u
          · rw [hbu]; simp [col, hne_uv.symm]
          · have hbv : b ≠ v := (G.ne_of_adj hab).symm
            have hnotu : ¬ G.Adj u b := fun hub => hno b hbu hbv hub hab
            simp [col, hne_uv.symm, hbu, hbv, hnotu]
        · by_cases hbu : b = u
          · rw [hbu] at hab ⊢
            have hvu : G.Adj u a := hab.symm
            simp [col, hau, hav, hvu]
          · by_cases hbv : b = v
            · rw [hbv] at hab ⊢
              have hnotu : ¬ G.Adj u a := fun hua => hno a hau hav hua hab.symm
              simp [col, hne_uv.symm, hau, hav, hnotu]
            · exact absurd hab (hind u v huv a b hau hav hbu hbv)
    have hcol2 : G.Colorable 2 := ⟨SimpleGraph.Coloring.mk col hvalid⟩
    have hle : G.chromaticNumber ≤ 2 := SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol2
    rw [hchi3] at hle
    norm_num at hle
  obtain ⟨w, hwu, hwv, huw, hvw⟩ := htri
  -- Every vertex z must be in {u, v, w}, otherwise z is isolated
  have hall : ∀ z : V, z = u ∨ z = v ∨ z = w := by
    intro z
    by_contra hz
    push Not at hz
    rcases hz with ⟨hzu, hzv, hzw⟩
    obtain ⟨p⟩ := hd.1.preconnected z u
    cases p with
    | nil => exact hzu rfl
    | cons hadj _ =>
      rename_i y _
      by_cases hyu : y = u
      · rw [hyu] at hadj
        exact hind v w hvw z u hzv hzw (G.ne_of_adj huv) hwu.symm hadj
      · by_cases hyv : y = v
        · rw [hyv] at hadj
          exact hind u w huw z v hzu hzw (G.ne_of_adj huv).symm hwv.symm hadj
        · exact hind u v huv z y hzu hzv hyu hyv hadj
  ext a b
  simp only [top_adj]
  constructor
  · exact fun hab => G.ne_of_adj hab
  · intro hab
    rcases hall a with rfl | rfl | rfl <;> rcases hall b with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact huv
    · exact huw
    · exact huv.symm
    · exact absurd rfl hab
    · exact hvw
    · exact huw.symm
    · exact hvw.symm
    · exact absurd rfl hab
