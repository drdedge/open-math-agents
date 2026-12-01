import OMAStatements.S_mo_121922

open OMA.S_mo_121922

private lemma expectation_productLaw {n : ℕ} (p h : Fin n → ℝ) :
    expectation (productLaw p) h = (∑ i : Fin n, h i * p i) ^ 2 := by
  unfold expectation productLaw
  rw [sq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma cycleGap_productLaw_nonneg (p : Fin 5 → ℝ) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ cycleGap (productLaw p) := by
  have haux : ∀ a b c d e : ℝ, 0 ≤ a → a ≤ b → a ≤ c → a ≤ d → a ≤ e →
      0 ≤ (a + b + c + d + e) ^ 2 - 4 * (a * b + b * c + c * d + d * e + e * a) := by
    intro a b c d e ha hab hac had hae
    set x := b - a
    set y := c - a
    set z := d - a
    set w := e - a
    have hx : 0 ≤ x := sub_nonneg.mpr hab
    have hy : 0 ≤ y := sub_nonneg.mpr hac
    have hz : 0 ≤ z := sub_nonneg.mpr had
    have hw : 0 ≤ w := sub_nonneg.mpr hae
    have hid : (a + b + c + d + e) ^ 2 - 4 * (a * b + b * c + c * d + d * e + e * a) =
        5 * a ^ 2 + 2 * a * (x + y + z + w) + (x - y + z - w) ^ 2 + 4 * x * w := by
      dsimp only [x, y, z, w]; ring
    rw [hid]
    nlinarith [sq_nonneg a, sq_nonneg (x - y + z - w)]
  have hexpand : cycleGap (productLaw p) =
      (p 0 + p 1 + p 2 + p 3 + p 4) ^ 2 -
        4 * (p 0 * p 1 + p 1 * p 2 + p 2 * p 3 + p 3 * p 4 + p 4 * p 0) := by
    unfold cycleGap productLaw
    simp only [Fin.sum_univ_five]
    ring
  rw [hexpand]
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 5)) p Finset.univ_nonempty
  fin_cases k
  · exact haux (p 0) (p 1) (p 2) (p 3) (p 4) (hp 0)
      (hk 1 (Finset.mem_univ _)) (hk 2 (Finset.mem_univ _))
      (hk 3 (Finset.mem_univ _)) (hk 4 (Finset.mem_univ _))
  · have h := haux (p 1) (p 2) (p 3) (p 4) (p 0) (hp 1)
      (hk 2 (Finset.mem_univ _)) (hk 3 (Finset.mem_univ _))
      (hk 4 (Finset.mem_univ _)) (hk 0 (Finset.mem_univ _))
    linarith
  · have h := haux (p 2) (p 3) (p 4) (p 0) (p 1) (hp 2)
      (hk 3 (Finset.mem_univ _)) (hk 4 (Finset.mem_univ _))
      (hk 0 (Finset.mem_univ _)) (hk 1 (Finset.mem_univ _))
    linarith
  · have h := haux (p 3) (p 4) (p 0) (p 1) (p 2) (hp 3)
      (hk 4 (Finset.mem_univ _)) (hk 0 (Finset.mem_univ _))
      (hk 1 (Finset.mem_univ _)) (hk 2 (Finset.mem_univ _))
    linarith
  · have h := haux (p 4) (p 0) (p 1) (p 2) (p 3) (hp 4)
      (hk 0 (Finset.mem_univ _)) (hk 1 (Finset.mem_univ _))
      (hk 2 (Finset.mem_univ _)) (hk 3 (Finset.mem_univ _))
    linarith

private noncomputable def hornMatrix : Joint 5 := fun ij =>
  if ij.1.1 = ij.2.1 then (7 : ℝ) / 75
  else if (ij.1.1 + 1) % 5 = ij.2.1 ∨ (ij.2.1 + 1) % 5 = ij.1.1 then (4 : ℝ) / 75
  else 0

private lemma hornMatrix_symProb : symmetricProbability hornMatrix := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hornMatrix] <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hornMatrix]
  · simp [Fin.sum_univ_five, hornMatrix]
    norm_num

private lemma hornMatrix_psd (h : Fin 5 → ℝ) : 0 ≤ expectation hornMatrix h := by
  have hexp : expectation hornMatrix h =
      ((7 : ℝ) * (h 0 + (4 / 7 : ℝ) * h 1 + (4 / 7 : ℝ) * h 4) ^ 2 +
       (33 / 7 : ℝ) * (h 1 + (28 / 33 : ℝ) * h 2 + (-16 / 33 : ℝ) * h 4) ^ 2 +
       (119 / 33 : ℝ) * (h 2 + (132 / 119 : ℝ) * h 3 + (64 / 119 : ℝ) * h 4) ^ 2 +
       (305 / 119 : ℝ) * (h 3 + (44 / 61 : ℝ) * h 4) ^ 2 +
       (75 / 61 : ℝ) * (h 4) ^ 2) / 75 := by
    unfold expectation hornMatrix
    simp only [Fin.sum_univ_five]
    norm_num
    ring
  rw [hexp]
  positivity

private lemma hornMatrix_cycleGap_neg : cycleGap hornMatrix < 0 := by
  unfold cycleGap hornMatrix
  simp only [Fin.sum_univ_five]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_121922.main := by
  have hpart2 : ∀ P ∈ mixtures 5, 0 ≤ cycleGap P := by
    intro P hP
    have hclosed : IsClosed {Q : Joint 5 | 0 ≤ cycleGap Q} := by
      have hcont : Continuous cycleGap := by
        unfold cycleGap
        refine Continuous.sub ?_ ?_
        · exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
            continuous_apply (i, j)
        · exact continuous_const.mul
            ((((continuous_apply (0, 1)).add (continuous_apply (1, 2))).add
              (continuous_apply (2, 3))).add (continuous_apply (3, 4)) |>.add
              (continuous_apply (4, 0)))
      exact isClosed_Ici.preimage hcont
    have hconv : Convex ℝ {Q : Joint 5 | 0 ≤ cycleGap Q} := by
      intro Q₁ hQ₁ Q₂ hQ₂ a b ha hb _
      change 0 ≤ cycleGap (a • Q₁ + b • Q₂)
      have hlin : cycleGap (a • Q₁ + b • Q₂) = a * cycleGap Q₁ + b * cycleGap Q₂ := by
        unfold cycleGap
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        ring
      rw [hlin]
      exact add_nonneg (mul_nonneg ha hQ₁) (mul_nonneg hb hQ₂)
    have hsub : mixtures 5 ⊆ {Q : Joint 5 | 0 ≤ cycleGap Q} := by
      refine closure_minimal (convexHull_min ?_ hconv) hclosed
      rintro _ ⟨p, hp, rfl⟩
      exact cycleGap_productLaw_nonneg p hp.1
    exact hsub hP
  refine ⟨?_, hpart2, ?_⟩
  · intro n P hP h
    have hclosed : IsClosed {Q : Joint n | 0 ≤ expectation Q h} := by
      have hcont : Continuous (fun Q : Joint n => expectation Q h) := by
        unfold expectation
        exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
          continuous_const.mul (continuous_apply (i, j))
      exact isClosed_Ici.preimage hcont
    have hconv : Convex ℝ {Q : Joint n | 0 ≤ expectation Q h} := by
      intro Q₁ hQ₁ Q₂ hQ₂ a b ha hb _
      change 0 ≤ expectation (a • Q₁ + b • Q₂) h
      have hlin : expectation (a • Q₁ + b • Q₂) h =
          a * expectation Q₁ h + b * expectation Q₂ h := by
        unfold expectation
        have hterm : ∀ i j : Fin n,
            (h i * h j) * (a * Q₁ (i, j) + b * Q₂ (i, j)) =
              a * ((h i * h j) * Q₁ (i, j)) + b * ((h i * h j) * Q₂ (i, j)) := fun i j => by ring
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hterm,
          Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hlin]
      exact add_nonneg (mul_nonneg ha hQ₁) (mul_nonneg hb hQ₂)
    have hsub : mixtures n ⊆ {Q : Joint n | 0 ≤ expectation Q h} := by
      refine closure_minimal (convexHull_min ?_ hconv) hclosed
      rintro _ ⟨p, _, rfl⟩
      change 0 ≤ expectation (productLaw p) h
      rw [expectation_productLaw]
      exact sq_nonneg _
    exact hsub hP
  · exact ⟨hornMatrix, hornMatrix_symProb, hornMatrix_psd, hornMatrix_cycleGap_neg,
      fun hmem => not_lt_of_ge (hpart2 hornMatrix hmem) hornMatrix_cycleGap_neg⟩
