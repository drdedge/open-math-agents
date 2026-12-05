import OMAStatements.S_mo_290855
import Mathlib

open OMA.S_mo_290855 Matrix in
theorem mo290855_gram (x y : Oct) : octGram x y = (columns x)ᵀ * columns y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [octGram, polar, OMA.S_mo_290855.P, octJ, octMul, octStar, columns, coeff,
      Matrix.mul_apply, Fin.sum_univ_four]

open OMA.S_mo_290855 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_290855.main := by
  intro x y z
  simp only [mo290855_gram, OMA.S_mo_290855.comm, tangent]
  generalize columns x = A
  generalize columns y = B
  generalize columns z = C
  simp only [fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  rw [fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, neg_zero, Matrix.mul_neg,
      Matrix.neg_mul, neg_neg, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add,
      Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose, neg_add_rev,
      Matrix.mul_assoc] <;> abel
