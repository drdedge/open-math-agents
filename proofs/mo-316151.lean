import OMAStatements.S_mo_316151

theorem OMA.solution : type_of% @OMA.S_mo_316151.main := by
  intro k hk
  let m : ℕ := 2 ^ k - 1
  have hm_pos : 0 < m := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hsub : {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = k} ⊆ (m.primeFactors : Set ℕ) := by
    rintro p ⟨hp, hord⟩
    have : Fact p.Prime := ⟨hp⟩
    have hpow : (2 : ZMod p) ^ k = 1 := by
      rw [← hord]
      exact pow_orderOf_eq_one (2 : ZMod p)
    have hcast : (m : ZMod p) = 0 := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.cast_sub h1]
      simp [hpow]
    have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp hcast
    exact Finset.mem_coe.mpr (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm_pos.ne'⟩)
  have hcard_le : {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = k}.ncard ≤ m.primeFactors.card := by
    rw [← Set.ncard_coe_finset m.primeFactors]
    exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  have hprod_le : 2 ^ m.primeFactors.card ≤ m := by
    calc 2 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ m.primeFactors, p := by
        apply Finset.prod_le_prod'
        intro p hp
        exact (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ m := Nat.le_of_dvd hm_pos (Nat.prod_primeFactors_dvd m)
  have hpow_lt : 2 ^ m.primeFactors.card < 2 ^ k := by omega
  have hlt : m.primeFactors.card < k := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_lt
  omega
