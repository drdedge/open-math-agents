import OMAStatements.S_mo_489033

open Polynomial OMA.S_mo_489033

private lemma deriv_iter_linear_pow (c : ℝ) (m j : ℕ) :
    derivative^[j] ((X - C c) ^ m) =
      if j ≤ m then (m.descFactorial j) • (X - C c) ^ (m - j) else 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases h1 : j + 1 ≤ m
    · have hj : j ≤ m := by omega
      rw [if_pos h1, if_pos hj, map_nsmul, derivative_pow]
      have hsub : derivative (X - C c) = (1 : Polynomial ℝ) := by simp
      rw [hsub, mul_one, show m - j - 1 = m - (j + 1) by omega]
      rw [nsmul_eq_mul, nsmul_eq_mul, Polynomial.C_eq_natCast, Nat.descFactorial_succ]
      push_cast
      ring
    · rw [if_neg h1]
      by_cases hj : j ≤ m
      · have hjm : j = m := by omega
        subst hjm
        rw [if_pos le_rfl]
        simp [map_nsmul]
      · rw [if_neg hj]
        simp

private lemma deriv_iter_mul (f g : Polynomial ℝ) (r : ℕ) :
    derivative^[r] (f * g) =
      ∑ j ∈ Finset.range (r + 1), r.choose j • (derivative^[j] f * derivative^[r - j] g) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp_rw [map_nsmul, derivative_mul]
    simp_rw [smul_add, Finset.sum_add_distrib]
    have h1 :
        ∑ j ∈ Finset.range (r + 1), r.choose j • (derivative (derivative^[j] f) * derivative^[r - j] g) =
          ∑ j ∈ Finset.range (r + 1), r.choose j • (derivative^[j + 1] f * derivative^[r + 1 - (j + 1)] g) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Function.iterate_succ_apply' derivative j f, Nat.add_sub_add_right]
    have h2 :
        ∑ j ∈ Finset.range (r + 1), r.choose j • (derivative^[j] f * derivative (derivative^[r - j] g)) =
          ∑ j ∈ Finset.range (r + 1), r.choose j • (derivative^[j] f * derivative^[r + 1 - j] g) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← Function.iterate_succ_apply' derivative (r - j) g,
        show (r - j).succ = r + 1 - j by omega]
    rw [h1, h2]
    let term : ℕ → Polynomial ℝ := fun j => derivative^[j] f * derivative^[r + 1 - j] g
    have hS1 :
        ∑ j ∈ Finset.range (r + 1), r.choose j • term (j + 1) =
          (∑ j ∈ Finset.Ico 1 (r + 1), r.choose (j - 1) • term j) + term (r + 1) := by
      rw [Finset.sum_range_succ, Nat.choose_self, one_smul]
      congr 1
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
      · intro a _ b _ h; omega
      · intro b hb; rw [Finset.mem_Ico] at hb
        exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; simp
    have hS2 :
        ∑ j ∈ Finset.range (r + 1), r.choose j • term j =
          term 0 + ∑ j ∈ Finset.Ico 1 (r + 1), r.choose j • term j := by
      rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < r + 1)]
      simp
    have hRHS :
        ∑ j ∈ Finset.range (r + 1 + 1), (r + 1).choose j • term j =
          term 0 + (∑ j ∈ Finset.Ico 1 (r + 1), (r + 1).choose j • term j) + term (r + 1) := by
      rw [Finset.sum_range_succ, Nat.choose_self, one_smul,
        Finset.sum_range_eq_add_Ico _ (by omega : 0 < r + 1)]
      simp
    change (∑ j ∈ Finset.range (r + 1), r.choose j • term (j + 1)) +
      (∑ j ∈ Finset.range (r + 1), r.choose j • term j) =
      ∑ j ∈ Finset.range (r + 1 + 1), (r + 1).choose j • term j
    rw [hS1, hS2, hRHS]
    have hmid :
        (∑ j ∈ Finset.Ico 1 (r + 1), r.choose (j - 1) • term j) +
          (∑ j ∈ Finset.Ico 1 (r + 1), r.choose j • term j) =
          ∑ j ∈ Finset.Ico 1 (r + 1), (r + 1).choose j • term j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Ico] at hj
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, add_smul]
    rw [← hmid]
    abel

private lemma choose_desc_id1 (n a k : ℕ) (hk : k ≤ n) :
    n.choose (n - k) * ((n + a).descFactorial (n - k) * (n + a).descFactorial k) =
      n.factorial * ((n + a).choose k * (n + a).choose (n - k)) := by
  have h1 : (n + a).descFactorial (n - k) = (n - k).factorial * (n + a).choose (n - k) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
  have h2 : (n + a).descFactorial k = k.factorial * (n + a).choose k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
  have h3 : n.choose (n - k) * (n - k).factorial * k.factorial = n.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show n - k ≤ n by omega)
    simpa [Nat.sub_sub_self hk] using this
  rw [h1, h2]
  calc n.choose (n - k) * ((n - k).factorial * (n + a).choose (n - k) * (k.factorial * (n + a).choose k))
      = (n.choose (n - k) * (n - k).factorial * k.factorial) * ((n + a).choose k * (n + a).choose (n - k)) := by ring
    _ = n.factorial * ((n + a).choose k * (n + a).choose (n - k)) := by rw [h3]

private lemma choose_desc_id2 (n a k : ℕ) (hk : k ≤ n) :
    (n + 2 * a).choose (n + a - k) * ((n + a).descFactorial (n + a - k) * (n + a).descFactorial (a + k)) =
      (n + 2 * a).factorial * ((n + a).choose k * (n + a).choose (n - k)) := by
  have h1 : (n + a).descFactorial (n + a - k) = (n + a - k).factorial * (n + a).choose (n + a - k) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
  have h2 : (n + a).descFactorial (a + k) = (a + k).factorial * (n + a).choose (a + k) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
  have hc1 : (n + a).choose (n + a - k) = (n + a).choose k :=
    Nat.choose_symm (by omega)
  have hc2 : (n + a).choose (a + k) = (n + a).choose (n - k) := by
    rw [← Nat.choose_symm (show n - k ≤ n + a by omega)]
    congr 1; omega
  have h3 : (n + 2 * a).choose (n + a - k) * (n + a - k).factorial * (a + k).factorial = (n + 2 * a).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show n + a - k ≤ n + 2 * a by omega)
    simpa [show n + 2 * a - (n + a - k) = a + k by omega] using this
  rw [h1, h2, hc1, hc2]
  calc (n + 2 * a).choose (n + a - k) *
        ((n + a - k).factorial * (n + a).choose k * ((a + k).factorial * (n + a).choose (n - k)))
      = ((n + 2 * a).choose (n + a - k) * (n + a - k).factorial * (a + k).factorial) *
        ((n + a).choose k * (n + a).choose (n - k)) := by ring
    _ = (n + 2 * a).factorial * ((n + a).choose k * (n + a).choose (n - k)) := by rw [h3]

theorem OMA.solution : type_of% @OMA.S_mo_489033.main := by
  constructor
  · intro n a
    unfold seed jacobiScaled
    rw [deriv_iter_mul]
    simp_rw [deriv_iter_linear_pow]
    rw [Finset.mul_sum, Finset.smul_sum]
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : n - k ≤ n + a := by omega
    have h2 : n - (n - k) ≤ n + a := by omega
    simp only [Nat.add_sub_cancel]
    rw [if_pos h1, if_pos h2]
    have he1 : n + a - (n - k) = a + k := by omega
    have he2 : n - (n - k) = k := by omega
    have he3 : n + a - k = a + (n - k) := by omega
    rw [he2, he1, he3]
    rw [smul_mul_smul_comm, smul_smul, choose_desc_id1 n a k hkn]
    rw [mul_smul_comm, smul_smul, mul_pow, pow_add, pow_add]
    simp only [nsmul_eq_mul]
    ring
  · intro n a
    have hEq : derivative^[n + 2 * a] (seed (n + a)) = (n + 2 * a).factorial • jacobiScaled n a := by
      unfold seed jacobiScaled
      rw [deriv_iter_mul]
      simp_rw [deriv_iter_linear_pow]
      rw [Finset.smul_sum]
      have hzero : ∀ j ∈ Finset.range (n + 2 * a + 1), j ∉ Finset.Icc a (n + a) →
          (n + 2 * a).choose j •
            ((if j ≤ n + a then (n + a).descFactorial j • (X - C (1 : ℝ)) ^ (n + a - j) else 0) *
             (if n + 2 * a - j ≤ n + a then (n + a).descFactorial (n + 2 * a - j) • (X - C (-1 : ℝ)) ^ (n + a - (n + 2 * a - j)) else 0)) = 0 := by
        intro j _ hj
        rw [Finset.mem_Icc] at hj
        by_cases hle : j ≤ n + a
        · have hgt : ¬ (n + 2 * a - j ≤ n + a) := by omega
          rw [if_neg hgt, mul_zero, smul_zero]
        · rw [if_neg hle, zero_mul, smul_zero]
      have hsub : Finset.Icc a (n + a) ⊆ Finset.range (n + 2 * a + 1) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub hzero]
      refine Finset.sum_bij (fun j _ => n + a - j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ h
        rw [Finset.mem_Icc] at hj₁ hj₂
        omega
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨n + a - k, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        set k := n + a - j with hk_def
        have hkn : k ≤ n := by omega
        have hj_eq : j = n + a - k := by omega
        have h1 : j ≤ n + a := by omega
        have h2 : n + 2 * a - j ≤ n + a := by omega
        have he1 : n + 2 * a - j = a + k := by omega
        have he2 : n + a - (a + k) = n - k := by omega
        rw [if_pos h1, if_pos h2, he1, he2, hj_eq]
        rw [smul_mul_smul_comm, smul_smul, smul_smul, choose_desc_id2 n a k hkn]
    refine ⟨hEq, fun x => ?_⟩
    rw [hEq, Polynomial.IsRoot, nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast]
    have hfac : ((n + 2 * a).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hfac, fun h => by rw [h, mul_zero]⟩
