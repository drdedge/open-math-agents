import OMAReductions.R_oeis_a078173_R1

open OMA.S_oeis_a078173

theorem OMA.solution : OMA.R_oeis_a078173_R1.H1 := by
  intro n hn
  refine ⟨⟨1, n + 1, by omega, by omega, by nlinarith, by ring⟩, ?_⟩
  rintro t ⟨r, s, hr, hrs, hst, heq⟩
  have hgt : n < r * s := by nlinarith
  have hd_pos : 0 < r * s - n := by omega
  have hmul : (r * s - n) * t = n * (r + s) := by
    have h1 : (r * s - n) * t + n * t = r * s * t := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    linarith
  have hbound : r + s ≤ (r * s - n) * (n + 2) := by
    by_cases hr1 : r = 1
    · subst hr1
      simp only [one_mul] at hgt ⊢
      have hs : n + 1 ≤ s := by omega
      have hsub : (s - n) * (n + 2) + n * (n + 2) = s * (n + 2) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      nlinarith
    · have hr2 : 2 ≤ r := by omega
      have hs2 : 2 ≤ s := by omega
      by_cases h1 : r * s = n + 1
      · have h2rs : 2 * (r + s) ≤ r * s + 4 := by nlinarith
        have hn3 : 3 ≤ n := by nlinarith
        have hsub : r * s - n = 1 := by omega
        rw [hsub, one_mul]
        omega
      · have hge2 : 2 ≤ r * s - n := by omega
        have hrs_le : r + s ≤ r * s := by nlinarith
        have hsub : (r * s - n) + n = r * s := Nat.sub_add_cancel (by omega)
        nlinarith
  have hmul_le : (r * s - n) * t ≤ (r * s - n) * (n * (n + 2)) := by
    calc (r * s - n) * t = n * (r + s) := hmul
      _ ≤ n * ((r * s - n) * (n + 2)) := Nat.mul_le_mul_left n hbound
      _ = (r * s - n) * (n * (n + 2)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul_le hd_pos
