import OMAReductions.R_oeis_a078173_R1

open OMA.S_oeis_a078173

theorem OMA.solution : OMA.R_oeis_a078173_R1.H2 := by
  intro n hn
  refine ⟨⟨1, 2 * n + 1, by omega, by omega, by omega, by ring⟩, ?_⟩
  rintro s ⟨r, t, hr, hrs, hst, heq⟩
  by_cases hr1 : r = 1
  · subst hr1
    have hs_gt : n < s := by nlinarith
    have hmul : (s - n) * t = n * (1 + s) := by
      have h1 : (s - n) * t + n * t = s * t := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      linarith
    have hle : (s - n) * s ≤ n * (1 + s) := by
      calc (s - n) * s ≤ (s - n) * t := Nat.mul_le_mul_left (s - n) hst
        _ = n * (1 + s) := hmul
    have hadd : (s - n) * s + n * s = s * s := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    nlinarith
  · have hr2 : 2 ≤ r := by omega
    have ht_pos : 0 < t := by omega
    have h3 : r * s * t ≤ 3 * n * t := by nlinarith
    have hrs3 : r * s ≤ 3 * n := Nat.le_of_mul_le_mul_right h3 ht_pos
    nlinarith
