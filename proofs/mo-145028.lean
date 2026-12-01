import OMAStatements.S_mo_145028
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_145028.main := by
  refine ⟨fun x y => ?_, ⟨by norm_num, by norm_num⟩, fun x y hx hy h1 h2 => ?_⟩
  · nlinarith [sq_nonneg (x - y)]
  · constructor <;> linarith
