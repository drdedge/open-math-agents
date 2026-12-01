import OMAStatements.S_mo_459818
import Mathlib

open Matrix OMA.S_mo_459818

private lemma mulVec_single_eq {n : ℕ} (M : Mat n) (i : Fin n) :
    M *ᵥ Pi.single i (1 : ℝ) = fun s => M s i := by
  ext s
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma fderiv_mulVec_eval {n : ℕ} (L : E n →L[ℝ] Mat n) (M : Mat n) (a b : E n) (j : Fin n) :
    (L (M *ᵥ a) *ᵥ b) j =
      ∑ i : Fin n, ∑ k : Fin n, a i * b k *
        (∑ s : Fin n, M s i * (L (Pi.single s 1)) j k) := by
  have hdecomp : M *ᵥ a = ∑ s : Fin n, ((M *ᵥ a) s) • Pi.single s (1 : ℝ) := by
    ext r
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hdecomp, map_sum]
  simp only [map_smul, Matrix.mulVec, dotProduct, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    arg 2; ext k
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun s _ => by ring

theorem OMA.solution : type_of% @OMA.S_mo_459818.main := by
  intro n g _ _ x
  constructor
  · intro h a b
    ext j
    rw [fderiv_mulVec_eval, fderiv_mulVec_eval]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    have hijk := h i j k
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hijk
    rw [hijk]
    ring
  · intro h i j k
    have hjk := congrFun (h (Pi.single i 1) (Pi.single k 1)) j
    rw [fderiv_mulVec_eval, fderiv_mulVec_eval] at hjk
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hjk
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact hjk
