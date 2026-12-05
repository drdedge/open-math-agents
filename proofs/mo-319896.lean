import OMAStatements.S_mo_319896
import Mathlib

open OMA.S_mo_319896

theorem OMA.solution : type_of% @OMA.S_mo_319896.main := by
  intro X op hd n
  refine ⟨?_, ?_⟩
  · intro i h x
    have f1 : ∀ m : ℕ, m ≠ m + 1 + 1 := fun m => by omega
    have f2 : ∀ m : ℕ, m + 1 + 1 ≠ m := fun m => by omega
    funext k
    rcases k with ⟨k, hk⟩
    by_cases h0 : k = i
    · subst h0
      simp [s, f1, f2]
      try (first | exact hd _ _ _ | exact (hd _ _ _).symm)
    · by_cases h1 : k = i + 1
      · subst h1
        simp [s, f1, f2]
        try (first | exact hd _ _ _ | exact (hd _ _ _).symm)
      · by_cases h2 : k = i + 1 + 1
        · subst h2
          simp [s, f1, f2]
          try (first | exact hd _ _ _ | exact (hd _ _ _).symm)
        · simp [s, h0, h1, h2]
  · intro i j hi hj x hij
    have e1 : i ≠ j := by omega
    have e2 : i ≠ j + 1 := by omega
    have e3 : i + 1 ≠ j := by omega
    have e5 : j ≠ i := by omega
    have e6 : j + 1 ≠ i := by omega
    have e7 : j ≠ i + 1 := by omega
    funext k
    rcases k with ⟨k, hk⟩
    by_cases h0 : k = i
    · subst h0
      simp [s, e1, e2, e3, e5, e6, e7]
    · by_cases h1 : k = i + 1
      · subst h1
        simp [s, e1, e2, e3, e5, e6, e7]
      · by_cases h2 : k = j
        · subst h2
          simp [s, e1, e2, e3, e5, e6, e7]
        · by_cases h3 : k = j + 1
          · subst h3
            simp [s, e1, e2, e3, e5, e6, e7]
          · simp [s, h0, h1, h2, h3, e1, e2, e3, e5, e6, e7]
