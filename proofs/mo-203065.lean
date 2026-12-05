import OMAStatements.S_mo_203065
import Mathlib

namespace MO203065

noncomputable def R0 (g : Bool × Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (if g.1 then !![0, 1; 1, 0] else 1) * (if g.2 then !![1, 0; 0, -1] else 1)

end MO203065

open OMA.S_mo_203065 MO203065 in
theorem OMA.solution : type_of% @OMA.S_mo_203065.main := by
  refine ⟨R0, ?_, ?_, ?_, ?_⟩
  · simp [R0]
  · intro g
    rw [Matrix.isUnit_iff_isUnit_det]
    rcases g with ⟨_ | _, _ | _⟩ <;> simp [R0, Matrix.det_fin_two]
  · intro g h
    rcases g with ⟨_ | _, _ | _⟩ <;> rcases h with ⟨_ | _, _ | _⟩ <;>
      first
        | (refine ⟨1, one_ne_zero, ?_⟩
           ext i j
           fin_cases i <;> fin_cases j <;>
             simp [R0, mul, Matrix.mul_apply, Fin.sum_univ_two]
           done)
        | (refine ⟨-1, by norm_num, ?_⟩
           ext i j
           fin_cases i <;> fin_cases j <;>
             simp [R0, mul, Matrix.mul_apply, Fin.sum_univ_two]
           done)
  · rintro ⟨s, hs, h⟩
    have h1 : s (true, false) * s (false, true) * (-1) = s (true, true) * (-1) := by
      have := congrFun (congrFun (h (true, false) (false, true)) 0) 1
      simpa [R0, mul, Matrix.mul_apply, Fin.sum_univ_two] using this
    have h2 : s (false, true) * s (true, false) * 1 = s (true, true) * (-1) := by
      have := congrFun (congrFun (h (false, true) (true, false)) 0) 1
      simpa [R0, mul, Matrix.mul_apply, Fin.sum_univ_two] using this
    apply hs (true, true)
    linear_combination (h1 + h2) / 2
