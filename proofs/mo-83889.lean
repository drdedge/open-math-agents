import OMAStatements.S_mo_83889
import Mathlib

open OMA.S_mo_83889 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83889.main) := by
  intro h
  have h0 := h 0 0 (by simp)
  have h1 : HasSum (fun n : ℕ => L n 0 * (0:ℝ) ^ n) (L 0 0 * (0:ℝ) ^ 0) :=
    hasSum_single 0 (fun n hn => by simp [hn])
  have h2 : ((0:ℝ) - 1)⁻¹ * Real.exp (-(0 * 0) / (0 - 1)) = -1 := by norm_num
  have h3 : L 0 0 * (0:ℝ) ^ 0 = 1 := by simp [L]
  have := h0.unique h1
  rw [h2, h3] at this
  norm_num at this
