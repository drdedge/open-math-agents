import OMAStatements.S_oeis_a053510
import Mathlib

private lemma all_lt : ∀ i : Fin 99, OMA.S_oeis_a053510.a (i.val + 1) < 10 := by
  decide

theorem OMA.solution : type_of% @OMA.S_oeis_a053510.main := by
  intro n h1 h99
  have h := all_lt ⟨n - 1, by omega⟩
  have heq : (n - 1) + 1 = n := by omega
  simpa [heq] using h
