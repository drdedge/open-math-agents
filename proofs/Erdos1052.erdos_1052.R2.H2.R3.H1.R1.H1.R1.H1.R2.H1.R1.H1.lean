import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1

-- The fixed-level bound was observed on the parent board by josephcsoti and
-- 7fff-zip, and used in the reduction by @quenzburn (PR #62950).
-- Choosing the size threshold above all possible Fermat divisors makes the
-- filtered set empty. The bound holds for any cutoff on the Fermat level.
private theorem fermat_divisor_le_of_level_le {t B q : ℕ} (h : t ≤ B)
    (hq : q ∣ 2 ^ (2 ^ t) + 1) : q ≤ 2 ^ (2 ^ B) + 1 := by
  exact (Nat.le_of_dvd (Nat.zero_lt_succ _) hq).trans
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.pow_le_pow_right (by decide : 0 < 2) h)) 1)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1.H1 := by
  classical
  intro c _ _
  let M : ℕ := 2 ^ (2 ^ (27 : ℕ)) + 1
  refine ⟨M, 0, ?_⟩
  intro a S
  dsimp only
  intro _ _ hlevel _ _ _ _
  apply le_of_eq
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  rintro q _ ⟨hd, m, hm, hlarge, _⟩
  have hq : q ≤ M := fermat_divisor_le_of_level_le hlevel hd
  have hM : M < m := lt_of_le_of_lt
    ((le_max_right c M).trans (le_max_right 29 (max c M))) hlarge
  have hmq : m ≤ 2 ^ 29 * m := Nat.le_mul_of_pos_left _ (by positivity)
  apply (not_lt_of_ge hq)
  apply hM.trans_le
  rw [hm]
  exact hmq.trans (Nat.le_succ _)
