import OMAStatements.S_mo_242374
import Mathlib

theorem aux_mo_242374 {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (d : V →ₗ[ℝ] W) (hd : Function.Surjective d) (P : Submodule ℝ V) :
    IsCompl (LinearMap.ker d) P ↔
      ∃! s : W →ₗ[ℝ] V, d.comp s = LinearMap.id ∧ LinearMap.range s = P := by
  constructor
  · intro h
    have hinj : Function.Injective (d.domRestrict P) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have hx' : (x : V) ∈ LinearMap.ker d ⊓ P := ⟨LinearMap.mem_ker.mpr hx, x.2⟩
      rw [h.inf_eq_bot] at hx'
      exact Subtype.ext ((Submodule.mem_bot ℝ).mp hx')
    have hsurj : Function.Surjective (d.domRestrict P) := by
      intro w
      obtain ⟨v, rfl⟩ := hd w
      have hv : v ∈ LinearMap.ker d ⊔ P := by rw [h.sup_eq_top]; trivial
      obtain ⟨k, hk, q, hq, rfl⟩ := Submodule.mem_sup.mp hv
      refine ⟨⟨q, hq⟩, ?_⟩
      show d q = d (k + q)
      rw [map_add, LinearMap.mem_ker.mp hk, zero_add]
    let e := LinearEquiv.ofBijective (d.domRestrict P) ⟨hinj, hsurj⟩
    refine ⟨P.subtype ∘ₗ e.symm.toLinearMap, ⟨?_, ?_⟩, ?_⟩
    · ext w
      exact e.apply_symm_apply w
    · rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
    · rintro s' ⟨h1, h2⟩
      ext w
      have hs'P : s' w ∈ P := h2 ▸ LinearMap.mem_range_self s' w
      have hd' : d (s' w) = w := by
        have := congrArg (fun f : W →ₗ[ℝ] W => f w) h1
        simpa using this
      have h3 : e ⟨s' w, hs'P⟩ = w := hd'
      have h4 := (e.eq_symm_apply).mpr h3
      show s' w = ((e.symm w : P) : V)
      rw [← h4]
  · rintro ⟨s, ⟨h1, h2⟩, -⟩
    have hds : ∀ w, d (s w) = w := fun w => by
      have := congrArg (fun f : W →ₗ[ℝ] W => f w) h1
      simpa using this
    subst h2
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      rintro x hx ⟨w, rfl⟩
      have hw : w = 0 := (hds w).symm.trans (LinearMap.mem_ker.mp hx)
      rw [hw, map_zero]
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro v
      rw [Submodule.mem_sup]
      refine ⟨v - s (d v), ?_, s (d v), LinearMap.mem_range_self s _, sub_add_cancel _ _⟩
      rw [LinearMap.mem_ker, map_sub, hds, sub_self]

theorem OMA.solution : type_of% @OMA.S_mo_242374.main := by
  intros
  apply aux_mo_242374
  assumption
