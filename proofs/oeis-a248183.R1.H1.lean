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

theorem OMA.solution : OMA.R_oeis_a248183_R1.H1 := by
  intro n hn
  change 0 < proposal n ∧ tail (proposal n) < 1 / (n : ℚ) ^ 2
  set s := Nat.sqrt (2 * n ^ 2 + 4)
  have hs_gt : 2 * n ^ 2 + 4 < (s + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt (2 * n ^ 2 + 4)
    nlinarith
  have hs_ge3 : 3 ≤ s := by
    have : 3 * 3 ≤ 2 * n ^ 2 + 4 := by nlinarith
    exact Nat.le_sqrt.mpr this
  set k := proposal n
  have hk_eq : k = (s - 1) / 2 := rfl
  refine ⟨by omega, ?_⟩
  rw [tail_formula]
  have h2k3 : s + 1 ≤ 2 * k + 3 := by omega
  have hsq : 2 * n ^ 2 + 4 < (2 * k + 3) ^ 2 :=
    lt_of_lt_of_le hs_gt (Nat.pow_le_pow_left h2k3 2)
  have hnat : n ^ 2 < 2 * (k + 1) * (k + 2) := by nlinarith
  have hrat : (n : ℚ) ^ 2 < 2 * ((k : ℚ) + 1) * ((k : ℚ) + 2) := by exact_mod_cast hnat
  have hpos1 : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
  have hpos2 : (0 : ℚ) < 2 * ((k : ℚ) + 1) * ((k : ℚ) + 2) := by positivity
  rw [one_div_lt_one_div hpos2 hpos1]
  exact hrat
