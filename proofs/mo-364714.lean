import OMAStatements.S_mo_364714

open scoped Matrix
open OMA.S_mo_364714

private lemma exists_nonorth_vec (e : Fin 3 → Vec) (he : ∀ i, dotProduct (e i) (e i) = 1) :
    ∃ w : Vec, w ≠ 0 ∧ ∀ i : Fin 3, dotProduct (e i) w ≠ 0 := by
  let poly : Fin 3 → Polynomial ℝ := fun i =>
    Polynomial.C (e i 0) + Polynomial.C (e i 1) * Polynomial.X +
      Polynomial.C (e i 2) * Polynomial.X ^ 2
  have hne : ∀ i : Fin 3, poly i ≠ 0 := by
    intro i h0
    have hc0 : (poly i).coeff 0 = 0 := by rw [h0]; simp
    have hc1 : (poly i).coeff 1 = 0 := by rw [h0]; simp
    have hc2 : (poly i).coeff 2 = 0 := by rw [h0]; simp
    simp only [poly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at hc0 hc1 hc2
    norm_num at hc0 hc1 hc2
    have hdot := he i
    simp only [dotProduct, Fin.sum_univ_three] at hdot
    nlinarith
  have hdeg : ∀ i : Fin 3, (poly i).natDegree ≤ 2 := by
    intro i
    dsimp only [poly]
    compute_degree!
  let bad : Finset ℝ := (poly 0).roots.toFinset ∪ (poly 1).roots.toFinset ∪ (poly 2).roots.toFinset
  have hbad_card : bad.card ≤ 6 := by
    have hcard_i : ∀ i : Fin 3, (poly i).roots.toFinset.card ≤ 2 := by
      intro i
      calc (poly i).roots.toFinset.card ≤ (poly i).roots.card := Multiset.toFinset_card_le _
        _ ≤ (poly i).natDegree := Polynomial.card_roots' (poly i)
        _ ≤ 2 := hdeg i
    have h1 := Finset.card_union_le ((poly 0).roots.toFinset ∪ (poly 1).roots.toFinset)
      (poly 2).roots.toFinset
    have h2 := Finset.card_union_le (poly 0).roots.toFinset (poly 1).roots.toFinset
    have := hcard_i 0
    have := hcard_i 1
    have := hcard_i 2
    dsimp only [bad]
    omega
  let S : Finset ℝ := ({0, 1, 2, 3, 4, 5, 6} : Finset ℕ).image (fun k : ℕ => (k : ℝ))
  have hS_card : S.card = 7 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective]
    decide
  have hne_sdiff : (S \ bad).Nonempty := by
    rw [← Finset.card_pos]
    have hsub := Finset.le_card_sdiff bad S
    omega
  obtain ⟨t, ht⟩ := hne_sdiff
  rw [Finset.mem_sdiff] at ht
  let w : Vec := ![1, t, t ^ 2]
  refine ⟨w, ?_, ?_⟩
  · intro hw0
    have := congrFun hw0 0
    simp [w] at this
  · intro i
    have hroot : t ∉ (poly i).roots := by
      intro hr
      apply ht.2
      fin_cases i
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hr))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hr))
      · exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hr)
    have heval : (poly i).eval t ≠ 0 := by
      intro hev
      exact hroot ((Polynomial.mem_roots (hne i)).mpr hev)
    have hdot_eq : dotProduct (e i) w = (poly i).eval t := by
      simp only [dotProduct, Fin.sum_univ_three, w, poly, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rwa [hdot_eq]

theorem OMA.solution : type_of% @OMA.S_mo_364714.main := by
  intro e he
  obtain ⟨w, hw0, hwnon⟩ := exists_nonorth_vec e he
  have hww_pos : 0 < dotProduct w w := by
    simp only [dotProduct, Fin.sum_univ_three]
    have h0 := sq_nonneg (w 0)
    have h1 := sq_nonneg (w 1)
    have h2 := sq_nonneg (w 2)
    by_contra hle
    push_neg at hle
    have hw_zero : w = 0 := by
      ext i
      fin_cases i
      · change w 0 = 0; nlinarith
      · change w 1 = 0; nlinarith
      · change w 2 = 0; nlinarith
    exact hw0 hw_zero
  let c : ℝ := (Real.sqrt (dotProduct w w))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hww_pos)
  let u : Vec := c • w
  have huu : dotProduct u u = 1 := by
    simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hsq : c * (c * dotProduct w w) = (Real.sqrt (dotProduct w w)) ^ 2 / (Real.sqrt (dotProduct w w)) ^ 2 := by
      dsimp only [c]
      rw [Real.sq_sqrt hww_pos.le]
      field_simp [(Real.sqrt_pos.mpr hww_pos).ne']
      rw [Real.sq_sqrt hww_pos.le]
    rw [hsq, div_self (by rw [Real.sq_sqrt hww_pos.le]; exact hww_pos.ne')]
  have heu : ∀ i, dotProduct (e i) u ≠ 0 := by
    intro i
    simp only [u, dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hc_pos.ne' (hwnon i)
  refine ⟨fun _ => 0, (0, u, 0), (0, -u, 0), ?_, ?_, ?_⟩
  · intro heq
    have hu_neg : u = -u := congrArg (fun x : ℝ × Vec × Vec => x.2.1) heq
    have hu0 : u = 0 := by
      ext i
      have := congrFun hu_neg i
      simp only [Pi.neg_apply] at this
      change u i = 0
      linarith
    rw [hu0] at huu
    simp at huu
  · refine ⟨by simp, huu, fun i => ⟨heu i, by simp⟩⟩
  · refine ⟨by simp, by simp [huu], fun i => ⟨by simp [heu i], by simp⟩⟩
