import OMAStatements.S_mo_84165
import Mathlib

open MvPolynomial in
open OMA.S_mo_84165 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84165.main) := by
  intro h
  have h1 := h (-1) (by norm_num) (fun _ => 1)
    (by intro h0; have := congrFun h0 0; simp at this)
    (by simp [F, Fin.sum_univ_five, Fin.prod_univ_five]; norm_num)
  obtain ⟨i, hi⟩ := h1
  apply hi
  simp only [F, Fin.sum_univ_five, Fin.prod_univ_five]
  fin_cases i <;>
    simp [pderiv_X, Pi.single_apply, Derivation.leibniz, Derivation.leibniz_pow] <;> norm_num
