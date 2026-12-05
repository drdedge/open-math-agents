import OMAStatements.S_mo_402233
import Mathlib

open OMA.S_mo_402233 in
theorem aux_mo_402233 (k : ℕ) :
    φ ^ (k + 1) = (Nat.fib (k + 1) : ℝ) * φ + (Nat.fib k : ℝ) := by
  have hφ : φ ^ 2 = φ + 1 := by
    unfold φ
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 4) * h5
  induction k with
  | zero => simp
  | succ n ih =>
    have h2 : (Nat.fib (n + 1 + 1) : ℝ) = Nat.fib n + Nat.fib (n + 1) := by
      exact_mod_cast Nat.fib_add_two
    rw [pow_succ, ih, h2]
    linear_combination (Nat.fib (n + 1) : ℝ) * hφ

open OMA.S_mo_402233 in
theorem OMA.solution : type_of% @OMA.S_mo_402233.main := by
  refine ⟨?_, ?_⟩
  · intro h
    have h1 := h 1 le_rfl
    simp [F] at h1
  · intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h := aux_mo_402233 (m + 1)
    show φ ^ (m + 1 + 1) = (Nat.fib (m + 1 + 1) : ℝ) * φ + (Nat.fib (m + 1 - 1 + 1) : ℝ)
    rw [Nat.add_sub_cancel]
    exact h
