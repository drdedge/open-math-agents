import OMAStatements.S_mo_332062
import Mathlib

open OMA.S_mo_332062 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332062.main) := by
  rintro ⟨C, hC, h⟩
  set p : lp (fun _ : ℕ => ℝ) 1 := lp.single (E := fun _ : ℕ => ℝ) 1 0 (1 : ℝ) with hp
  have hp0 : p 0 = 1 := lp.single_apply_self (E := fun _ : ℕ => ℝ) 1 0 (1 : ℝ)
  have hpne : ∀ i, i ≠ 0 → p i = 0 := fun i hi => lp.single_apply_ne (E := fun _ : ℕ => ℝ) 1 0 (1 : ℝ) hi
  have hnn : ∀ i, 0 ≤ p i := by
    intro i
    by_cases hi : i = 0
    · subst hi; rw [hp0]; norm_num
    · rw [hpne i hi]
  have hanti : Antitone p := by
    intro i j hij
    by_cases hj : j = 0
    · have hi : i = 0 := by omega
      rw [hi, hj]
    · rw [hpne j hj]; exact hnn i
  have hnorm : ‖p‖ = 1 := by rw [hp, lp.norm_single (E := fun _ : ℕ => ℝ) zero_lt_one, norm_one]
  have key := h p (1 / 2) hnn hanti hnorm (by norm_num) (by norm_num)
  have hphi : phi p (1 / 2) = 0 := by
    unfold phi
    have hcut : cutoff p (1 / 2) ≤ 1 := by
      unfold cutoff
      apply Nat.sInf_le
      show (∑' j : ℕ, p (1 + j)) ≤ 1 / 2
      have h0 : ∀ j : ℕ, p (1 + j) = 0 := fun j => hpne _ (by omega)
      simp only [h0, tsum_zero]
      norm_num
    have hI : Finset.Ico 1 (cutoff p (1 / 2)) = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hI, Finset.sum_empty, Real.zero_rpow (by norm_num)]
  rw [hphi, mul_zero] at key
  have hbdd : ∀ t : ℝ, 0 ≤ t →
      BddBelow {v | ∃ (a : lp (fun _ : ℕ => ℝ) 1) (b : lp (fun _ : ℕ => ℝ) 2),
        (∀ i, a i + b i = p i) ∧ v = ‖a‖ + t * ‖b‖} := by
    intro t ht
    refine ⟨0, ?_⟩
    rintro v ⟨a, b, -, rfl⟩
    exact add_nonneg (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))
  have hmem : ∀ t : ℝ,
      t ∈ {v | ∃ (a : lp (fun _ : ℕ => ℝ) 1) (b : lp (fun _ : ℕ => ℝ) 2),
        (∀ i, a i + b i = p i) ∧ v = ‖a‖ + t * ‖b‖} := by
    intro t
    refine ⟨0, lp.single (E := fun _ : ℕ => ℝ) 2 0 (1 : ℝ), fun i => ?_, ?_⟩
    · show (0 : ℝ) + _ = _
      rw [zero_add]
      rfl
    · rw [norm_zero, lp.norm_single (E := fun _ : ℕ => ℝ) zero_lt_two, norm_one]; ring
  have hA : ∀ t : ℝ, 0 ≤ t → kFunctional p t ≤ t :=
    fun t ht => csInf_le (hbdd t ht) (hmem t)
  have hB : (1 : ℝ) - 1 / 2 ≤ kFunctional p 1 := by
    apply le_csInf ⟨1, hmem 1⟩
    rintro v ⟨a, b, hab, rfl⟩
    have h1 := lp.norm_apply_le_norm (by norm_num) a 0
    have h2 := lp.norm_apply_le_norm (by norm_num) b 0
    have h3 := norm_add_le (a 0) (b 0)
    rw [hab 0, hp0, norm_one] at h3
    linarith
  have hpsi : (1 : ℝ) / 2 ≤ psi p (1 / 2) := by
    unfold psi
    have hne : {t : ℝ | 0 ≤ t ∧ 1 - 1 / 2 ≤ kFunctional p t}.Nonempty := ⟨1, zero_le_one, hB⟩
    refine le_csInf hne ?_
    rintro t ⟨ht0, ht⟩
    have := hA t ht0
    linarith
  linarith
