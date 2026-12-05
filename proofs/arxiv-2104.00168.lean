import OMAStatements.S_arxiv_2104_00168
import Mathlib.Tactic

namespace Proof_arxiv_2104_00168

open OMA.S_arxiv_2104_00168

lemma mem_centralizer_iff (A X : Mat₂) :
    X ∈ centralizer A ↔ A * X = X * A := by
  rw [centralizer, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, sub_eq_zero]

end Proof_arxiv_2104_00168

open Proof_arxiv_2104_00168 OMA.S_arxiv_2104_00168

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_00168.main := by
  intro a b _ _ hab
  refine ⟨?_, ?_, ?_⟩
  · let A₁ : Mat₂ := !![a, 0; 0, b]
    have e₁ : centralizer A₁ ≃ₗ[ℂ] (ℂ × ℂ) :=
      { toFun := fun X => (X.1 0 0, X.1 1 1)
        invFun := fun p => ⟨!![p.1, 0; 0, p.2], by
          rw [mem_centralizer_iff]
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [A₁, Matrix.mul_apply, Fin.sum_univ_two] <;> ring⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun X => by
          have hcom : A₁ * X.1 = X.1 * A₁ := (mem_centralizer_iff A₁ X.1).mp X.2
          have h01_eq := congr_arg (fun M : Mat₂ => M 0 1) hcom
          have h10_eq := congr_arg (fun M : Mat₂ => M 1 0) hcom
          simp only [A₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            zero_mul, mul_zero, add_zero, zero_add] at h01_eq h10_eq
          have h01 : X.1 0 1 = 0 := by
            have hmul : (a - b) * X.1 0 1 = 0 := by linear_combination h01_eq
            exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hab)
          have h10 : X.1 1 0 = 0 := by
            have hmul : (b - a) * X.1 1 0 = 0 := by linear_combination h10_eq
            exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hab.symm)
          ext i j
          fin_cases i <;> fin_cases j <;> simp [h01, h10]
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [e₁.finrank_eq, Module.finrank_prod, Module.finrank_self]
  · have htop : centralizer (a • (1 : Mat₂)) = ⊤ := by
      rw [eq_top_iff]
      intro X _
      rw [mem_centralizer_iff]
      simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    rw [htop, (Submodule.topEquiv : (⊤ : Submodule ℂ Mat₂) ≃ₗ[ℂ] Mat₂).finrank_eq,
      Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
  · let A₃ : Mat₂ := !![a, 1; 0, a]
    have e₃ : centralizer A₃ ≃ₗ[ℂ] (ℂ × ℂ) :=
      { toFun := fun X => (X.1 0 0, X.1 0 1)
        invFun := fun p => ⟨!![p.1, p.2; 0, p.1], by
          rw [mem_centralizer_iff]
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [A₃, Matrix.mul_apply, Fin.sum_univ_two] <;> ring⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun X => by
          have hcom : A₃ * X.1 = X.1 * A₃ := (mem_centralizer_iff A₃ X.1).mp X.2
          have h00_eq := congr_arg (fun M : Mat₂ => M 0 0) hcom
          have h01_eq := congr_arg (fun M : Mat₂ => M 0 1) hcom
          simp only [A₃, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            mul_zero, add_zero, one_mul, mul_one] at h00_eq h01_eq
          have h10 : X.1 1 0 = 0 := by linear_combination h00_eq
          have h11 : X.1 1 1 = X.1 0 0 := by linear_combination h01_eq
          ext i j
          fin_cases i <;> fin_cases j <;> simp [h10, h11]
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [e₃.finrank_eq, Module.finrank_prod, Module.finrank_self]
