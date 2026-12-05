import OMAStatements.S_mo_334657
import Mathlib

open Polynomial OMA.S_mo_334657 in
theorem OMA.solution : type_of% @OMA.S_mo_334657.main := by
  have hP : ∀ c : ℂ, P.eval c = (c ^ 5 - c) ^ 4 := by
    intro c; simp [P]
  have hd : ∀ c : ℂ, (derivative P).eval c = 4 * (c ^ 5 - c) ^ 3 * (5 * c ^ 4 - 1) := by
    intro c
    have hder : derivative P = C (4 : ℂ) * (X ^ 5 - X) ^ 3 * (C (5 : ℂ) * X ^ 4 - 1) := by
      unfold P
      rw [derivative_pow, derivative_sub, derivative_X_pow, derivative_X]
      norm_num
    rw [hder]
    simp
  have key : ∀ c : ℂ, (c ^ 5 - c) ^ 4 = c ^ 4 * (c ^ 4 - 1) ^ 4 := by
    intro c; ring
  refine ⟨?_, ?_⟩
  · ext v
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [hd] at hc
      rw [hP]
      rcases mul_eq_zero.mp hc with h | h
      · left
        rcases mul_eq_zero.mp h with h' | h'
        · norm_num at h'
        · have h0 : c ^ 5 - c = 0 := pow_eq_zero_iff (by norm_num) |>.mp h'
          rw [h0]; norm_num
      · right
        have h4 : c ^ 4 = 1 / 5 := by linear_combination (1 / 5) * h
        rw [key, h4]; norm_num
    · rintro (rfl | rfl)
      · exact ⟨0, by rw [hd]; norm_num, by rw [hP]; norm_num⟩
      · obtain ⟨c, hc⟩ : ∃ c : ℂ, c ^ 4 = 1 / 5 :=
          IsAlgClosed.exists_pow_nat_eq (1 / 5 : ℂ) (by norm_num : 0 < 4)
        refine ⟨c, ?_, ?_⟩
        · rw [hd]
          have h0 : 5 * c ^ 4 - 1 = 0 := by rw [hc]; norm_num
          rw [h0, mul_zero]
        · rw [hP, key, hc]; norm_num
  · intro x hx
    rw [hP]
    have h1 : x ^ 5 - x = 1 := by linear_combination hx
    rw [h1]; norm_num
