import OMAStatements.S_oeis_a380038

open OMA.S_oeis_a380038

private lemma entry_zero_eq_zero : ∀ s n k : ℕ, n + k = s → 1 ≤ n →
    entry (fun _ => 0) n k = 0 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
      intro n k hs hn
      rw [entry]
      by_cases hk0 : k = 0
      · have hn0 : n ≠ 0 := by omega
        simp [hk0, hn0]
      · by_cases hnk : n < k
        · simp [hk0, hnk]
        · simp only [hk0, hnk, ↓reduceIte]
          have h1 : entry (fun _ => 0) (n - k) k = 0 := by
            by_cases hnk0 : n - k = 0
            · rw [hnk0, entry]
              have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
              simp [hk0, hkpos]
            · exact ih (n - k + k) (by omega) (n - k) k rfl (by omega)
          have h2 : entry (fun _ => 0) (n - k + 1) (k - 1) = 0 :=
            ih (n - k + 1 + (k - 1)) (by omega) (n - k + 1) (k - 1) rfl (by omega)
          rw [h1, h2, sub_self]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a380038.main) := by
  rintro ⟨N, hN⟩
  let m : ℕ := N + 1
  let p : ℕ := m * (3 * m + 1) / 2
  let n : ℕ := p + 1
  have hn_ge : N ≤ n := by
    have hm1 : 1 ≤ m := by omega
    have h1 : m * 2 ≤ m * (3 * m + 1) := Nat.mul_le_mul_left m (by omega)
    have hp_ge : m ≤ p := by omega
    omega
  have hle := hN n hn_ge (fun _ => 0)
  have hzero : rowNorm (fun _ => 0) n = 0 := by
    unfold rowNorm
    apply Finset.sum_eq_zero
    intro k _
    have h0 := entry_zero_eq_zero (n + k) n k rfl (by omega)
    simp [h0]
  have hp_pent : ∃ z : ℤ, z * (3 * z + 1) / 2 = (p : ℤ) := by
    refine ⟨(m : ℤ), ?_⟩
    have heven : 2 ∣ m * (3 * m + 1) := by
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [hr]; exact ⟨r * (3 * (r + r) + 1), by ring⟩
      · rw [hr]; exact ⟨(2 * r + 1) * (3 * r + 2), by ring⟩
    have hmul : 2 * p = m * (3 * m + 1) := Nat.mul_div_cancel' heven
    have hmulZ : (2 : ℤ) * (p : ℤ) = (m : ℤ) * (3 * (m : ℤ) + 1) := by exact_mod_cast hmul
    omega
  have hpc_abs : (pentagonalCoefficient p).natAbs = 1 := by
    unfold pentagonalCoefficient
    rw [dif_pos hp_pent]
    simp
  have hpos : 1 ≤ rowNorm pentagonalCoefficient n := by
    unfold rowNorm
    have hmem : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have h0_le := Finset.single_le_sum (f := fun k => (entry pentagonalCoefficient n k).natAbs)
      (fun _ _ => Nat.zero_le _) hmem
    have he0 : entry pentagonalCoefficient n 0 = pentagonalCoefficient p := by
      rw [entry]
      simp [n]
    rw [he0, hpc_abs] at h0_le
    exact h0_le
  omega
