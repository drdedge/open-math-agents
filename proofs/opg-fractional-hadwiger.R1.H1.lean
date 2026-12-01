import OMAReductions.R_opg_fractional_hadwiger_R1

open OMA.S_opg_fractional_hadwiger

theorem OMA.solution : OMA.R_opg_fractional_hadwiger_R1.H1 := by
  intro V _ _ G
  let n : ℕ := G.chromaticNumber.toNat
  have hcol_card : G.Colorable (Fintype.card V) :=
    ⟨SimpleGraph.Coloring.mk (Fintype.equivFin V)
      (fun h => (Fintype.equivFin V).injective.ne h.ne)⟩
  have hne_top : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcol_card.chromaticNumber_le
  have hcol_n : G.Colorable n :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mp (ENat.natCast_toNat hne_top).symm.le
  obtain ⟨c⟩ := hcol_n
  let S : Fin n → Finset V := fun i => Finset.univ.filter (fun v => c v = i)
  let classes : Finset (Finset V) := Finset.univ.image S
  let w : Finset V → ℝ := fun I => if I ∈ classes then 1 else 0
  have hbdd : BddBelow {s : ℝ | ∃ w : Finset V → ℝ, (∀ I, 0 ≤ w I) ∧
      (∀ I, w I ≠ 0 → G.IsIndepSet (I : Set V)) ∧
      (∀ v : V, 1 ≤ ∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I), w I) ∧
      s = ∑ I, w I} := by
    refine ⟨0, ?_⟩
    rintro s ⟨w', hw', _, _, rfl⟩
    exact Finset.sum_nonneg (fun I _ => hw' I)
  have hmem : (∑ I, w I) ∈ {s : ℝ | ∃ w : Finset V → ℝ, (∀ I, 0 ≤ w I) ∧
      (∀ I, w I ≠ 0 → G.IsIndepSet (I : Set V)) ∧
      (∀ v : V, 1 ≤ ∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I), w I) ∧
      s = ∑ I, w I} := by
    refine ⟨w, ?_, ?_, ?_, rfl⟩
    · intro I
      dsimp only [w]
      split_ifs <;> norm_num
    · intro I hI
      have hIcls : I ∈ classes := by
        by_contra hnot
        exact hI (if_neg hnot)
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hIcls
      intro u hu v hv _ hadj
      have hcu : c u = i := (Finset.mem_filter.mp hu).2
      have hcv : c v = i := (Finset.mem_filter.mp hv).2
      exact c.valid hadj (hcu.trans hcv.symm)
    · intro v
      have hmem_filt : S (c v) ∈ Finset.univ.filter (fun I : Finset V => v ∈ I) := by
        simp [S]
      have hmem_cls : S (c v) ∈ classes := Finset.mem_image_of_mem S (Finset.mem_univ (c v))
      calc (1 : ℝ) = w (S (c v)) := by simp [w, hmem_cls]
        _ ≤ ∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I), w I :=
          Finset.single_le_sum (f := w)
            (fun I _ => by dsimp only [w]; split_ifs <;> norm_num) hmem_filt
  have hsum_eq : ∑ I, w I = (classes.card : ℝ) := by
    simp [w]
  have hcard_le : classes.card ≤ n := by
    calc classes.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := Finset.card_fin n
  calc chif G ≤ ∑ I, w I := csInf_le hbdd hmem
    _ = (classes.card : ℝ) := hsum_eq
    _ ≤ (n : ℝ) := by exact_mod_cast hcard_le
    _ = chi G := rfl
