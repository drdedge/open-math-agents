import OMAReductions.R_oeis_a248183_R1
import Mathlib

open OMA.S_oeis_a248183

private lemma tail_formula (k : ℕ) :
    tail k = 1 / (2 * ((k : ℚ) + 1) * ((k : ℚ) + 2)) := by
  unfold tail
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih]
    push_cast
    have h1 : (k : ℚ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℚ) + 2 ≠ 0 := by positivity
    have h3 : (k : ℚ) + 3 ≠ 0 := by positivity
    field_simp
    ring

private lemma odd_sq_ne_two_sq_add_three_or_four (m n : ℕ) :
    (2 * m + 3) ^ 2 ≠ 2 * n ^ 2 + 3 ∧ (2 * m + 3) ^ 2 ≠ 2 * n ^ 2 + 4 := by
  have hL : (2 * m + 3) ^ 2 % 8 = 1 := by
    have h1 : (2 * m + 3) ^ 2 % 8 = ((2 * m + 3) % 8 * ((2 * m + 3) % 8)) % 8 := by
      simp [sq, Nat.mul_mod]
    rw [h1]
    have hm : m % 4 < 4 := Nat.mod_lt m (by omega)
    have h2m : (2 * m + 3) % 8 = (2 * (m % 4) + 3) % 8 := by omega
    rw [h2m]
    generalize m % 4 = a at hm ⊢
    interval_cases a <;> decide
  have hR : (2 * n ^ 2) % 8 = 0 ∨ (2 * n ^ 2) % 8 = 2 := by
    have h1 : (2 * n ^ 2) % 8 = (2 * ((n % 4) * (n % 4))) % 8 := by
      have : n ^ 2 % 4 = ((n % 4) * (n % 4)) % 4 := by simp [sq, Nat.mul_mod]
      omega
    rw [h1]
    have hn : n % 4 < 4 := Nat.mod_lt n (by omega)
    generalize n % 4 = b at hn ⊢
    interval_cases b <;> decide
  omega

theorem OMA.solution : OMA.R_oeis_a248183_R1.H2 := by
  intro n hn m ⟨_hm_pos, hm_lt⟩
  rw [tail_formula] at hm_lt
  have hpos1 : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
  have hpos2 : (0 : ℚ) < 2 * ((m : ℚ) + 1) * ((m : ℚ) + 2) := by positivity
  rw [one_div_lt_one_div hpos2 hpos1] at hm_lt
  have hnat : n ^ 2 < 2 * (m + 1) * (m + 2) := by exact_mod_cast hm_lt
  set s := Nat.sqrt (2 * n ^ 2 + 4)
  have hs_le : s ^ 2 ≤ 2 * n ^ 2 + 4 := by
    have h := Nat.sqrt_le (2 * n ^ 2 + 4)
    nlinarith
  by_contra hlt
  change ¬ (s - 1) / 2 ≤ m at hlt
  have h2m3 : 2 * m + 3 ≤ s := by omega
  have hsq_le : (2 * m + 3) ^ 2 ≤ 2 * n ^ 2 + 4 :=
    le_trans (Nat.pow_le_pow_left h2m3 2) hs_le
  have hsq_ge : 2 * n ^ 2 + 3 ≤ (2 * m + 3) ^ 2 := by nlinarith
  have hne := odd_sq_ne_two_sq_add_three_or_four m n
  omega
