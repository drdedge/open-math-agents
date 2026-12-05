import OMAStatements.S_mo_482599
import Mathlib

open OMA.S_mo_482599 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482599.main) := by
  intro h
  have hplane : IsProjPlane (Set.univ : Set Empty) (∅ : Set (Set Empty)) := by
    refine ⟨by simp, fun x => x.elim, by simp, by simp, by simp⟩
  have hchar : HasCharacteristic (Set.univ : Set Empty) (∅ : Set (Set Empty)) 2 := by
    intro Q hQ
    obtain ⟨_, h4, _⟩ := hQ
    rw [Set.eq_empty_of_isEmpty Q] at h4
    simp at h4
  obtain ⟨D, _, φ, _⟩ := h Empty ∅ hplane 2 Nat.prime_two hchar
  exact (φ.symm (Projectivization.mk D (fun _ => (1 : D))
    (fun h0 => one_ne_zero (congrFun h0 0)))).elim
