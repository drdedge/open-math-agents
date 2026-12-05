import OMAStatements.S_mo_76136
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_76136.main := by
  intro ω
  have h := fourierIntegral_gaussian (b := (1 : ℂ)) (by simp) (ω : ℂ)
  first
    | exact h
    | simpa using h
    | (convert h using 3 <;> push_cast <;> ring_nf)
