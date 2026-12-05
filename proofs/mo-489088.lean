import OMAStatements.S_mo_489088
import Mathlib

open scoped ComplexOrder
open CStarModule

theorem OMA.solution : type_of% @OMA.S_mo_489088.main := by
  intro A E _ _ _ _ _ _ _ _ P Q hP hQ D Dadj hadj a ha
  refine ⟨?_, ?_⟩
  · intro x h
    have hcont : ∀ u : E, Continuous (fun y : E => inner A u y) := fun u =>
      (CStarModule.continuous_inner (A := A) (E := E)).comp (continuous_const.prodMk continuous_id)
    have hfun : (fun y : E => inner A (D ⟨a • (x : E), h⟩) y) = fun y : E => inner A (a • D x) y := by
      refine Continuous.ext_on hQ (hcont _) (hcont _) ?_
      intro y hy
      show inner A (D ⟨a • (x : E), h⟩) y = inner A (a • D x) y
      have e1 := hadj ⟨a • (x : E), h⟩ ⟨y, hy⟩
      have e2 := hadj x ⟨y, hy⟩
      simp only [CStarModule.inner_op_smul_left] at e1 ⊢
      rw [e1, e2]
    have hall : ∀ y : E, inner A (D ⟨a • (x : E), h⟩) y = inner A (a • D x) y := fun y => congrFun hfun y
    have hz : innerₛₗ (A := A) (E := E) (D ⟨a • (x : E), h⟩ - a • D x) (D ⟨a • (x : E), h⟩ - a • D x) = 0 := by
      rw [show innerₛₗ (A := A) (E := E) (D ⟨a • (x : E), h⟩ - a • D x) = innerₛₗ (A := A) (E := E) (D ⟨a • (x : E), h⟩) - innerₛₗ (A := A) (E := E) (a • D x) from map_sub _ _ _, LinearMap.sub_apply,innerₛₗ_apply, innerₛₗ_apply, hall, sub_self]
    rw [innerₛₗ_apply] at hz
    exact sub_eq_zero.mp (CStarModule.inner_self.mp hz)
  · intro L
    have key : ∀ (u v w : P), (u : E) = v + w → D u = D v + D w := by
      intro u v w huvw
      rw [← map_add]
      congr 1
      exact Subtype.ext huvw
    have key2 : ∀ (c : ℂ) (u v : P), (u : E) = c • (v : E) → D u = c • D v := by
      intro c u v huv
      rw [← map_smul]
      congr 1
      exact Subtype.ext huv
    refine ⟨{
      toFun := fun x => D ⟨L a x.val, x.property.1⟩ - L a (D ⟨x.val, x.property.2⟩)
      map_add' := by
        intro x y
        have e1 := key ⟨L a (x + y).val, (x + y).property.1⟩ ⟨L a x.val, x.property.1⟩ ⟨L a y.val, y.property.1⟩ (by simp)
        have e2 := key ⟨(x + y).val, (x + y).property.2⟩ ⟨x.val, x.property.2⟩ ⟨y.val, y.property.2⟩ (by simp)
        show D ⟨L a (x + y).val, (x + y).property.1⟩ - L a (D ⟨(x + y).val, (x + y).property.2⟩) = (D ⟨L a x.val, x.property.1⟩ - L a (D ⟨x.val, x.property.2⟩)) + (D ⟨L a y.val, y.property.1⟩ - L a (D ⟨y.val, y.property.2⟩))
        rw [e1, e2, map_add]
        abel
      map_smul' := by
        intro c x
        have e1 := key2 c ⟨L a (c • x).val, (c • x).property.1⟩ ⟨L a x.val, x.property.1⟩ (by simp)
        have e2 := key2 c ⟨(c • x).val, (c • x).property.2⟩ ⟨x.val, x.property.2⟩ (by simp)
        show D ⟨L a (c • x).val, (c • x).property.1⟩ - L a (D ⟨(c • x).val, (c • x).property.2⟩) = c • (D ⟨L a x.val, x.property.1⟩ - L a (D ⟨x.val, x.property.2⟩))
        rw [e1, e2, map_smul, smul_sub] }, fun x => rfl, fun C' hC' => LinearMap.ext fun x => ?_⟩
    rw [hC' x]
    rfl
