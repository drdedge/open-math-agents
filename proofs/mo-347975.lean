import OMAStatements.S_mo_347975
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_347975.main := by
  intro V J E _ _ _ _ _ q hq onto _ _ _ r hr f hf det_tensor b
  obtain ⟨v, rfl⟩ := onto b
  obtain ⟨φ, hv, hφ⟩ := hq v
  have hqc : Continuous q := hq.continuous
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  let s : J → J := fun u => q ((r : ℂ)⁻¹ • φ.symm u)
  have hs : ∀ u ∈ φ.target, r • s u = u := by
    intro u hu
    show r • q ((r : ℂ)⁻¹ • φ.symm u) = u
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ r, smul_smul, mul_inv_cancel₀ hr0, one_smul, hφ]
    exact φ.right_inv hu
  have hsc : ContinuousOn s φ.target :=
    hqc.comp_continuousOn ((continuous_const_smul ((r : ℂ)⁻¹)).comp_continuousOn φ.continuousOn_symm)
  have hfs : ∀ u ∈ φ.target, ∀ e' : E, f (s u +ᵥ e') = u + f e' := by
    intro u hu e'
    rw [det_tensor, hs u hu]
  have hfneg : ∀ x : E, f x ∈ φ.target → f (-s (f x) +ᵥ x) = 0 := by
    intro x hx
    rw [det_tensor, smul_neg, hs _ hx, neg_add_cancel]
  refine ⟨φ.target, φ.open_target, ?_, ?_⟩
  · rw [hφ]; exact φ.map_source hv
  · have c1 : Continuous (fun x : f ⁻¹' φ.target => s (f x.1)) :=
      hsc.comp_continuous (hf.comp continuous_subtype_val) (fun x => x.2)
    have c2 : Continuous (fun p : φ.target × {e' : E // f e' = 0} => s p.1.1) :=
      hsc.comp_continuous (continuous_subtype_val.comp continuous_fst) (fun p => p.1.2)
    refine ⟨{
      toFun := fun x => (⟨f x.1, x.2⟩, ⟨-s (f x.1) +ᵥ x.1, hfneg x.1 x.2⟩)
      invFun := fun p => ⟨s p.1.1 +ᵥ p.2.1, by
        show f (s p.1.1 +ᵥ p.2.1) ∈ φ.target
        rw [hfs _ p.1.2, p.2.2, add_zero]; exact p.1.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        show s (f x.1) +ᵥ (-s (f x.1) +ᵥ x.1) = x.1
        rw [vadd_vadd, add_neg_cancel, zero_vadd]
      right_inv := by
        intro p
        have h1 : f (s p.1.1 +ᵥ p.2.1) = p.1.1 := by
          rw [hfs _ p.1.2, p.2.2, add_zero]
        apply Prod.ext
        · apply Subtype.ext
          exact h1
        · apply Subtype.ext
          show -s (f (s p.1.1 +ᵥ p.2.1)) +ᵥ (s p.1.1 +ᵥ p.2.1) = p.2.1
          rw [h1, vadd_vadd, neg_add_cancel, zero_vadd]
      continuous_toFun := by
        refine Continuous.prodMk ?_ ?_
        · exact Continuous.subtype_mk (hf.comp continuous_subtype_val) _
        · exact Continuous.subtype_mk (c1.neg.vadd continuous_subtype_val) _
      continuous_invFun := by
        exact Continuous.subtype_mk (c2.vadd (continuous_subtype_val.comp continuous_snd)) _ }, ?_⟩
    intro x
    rfl
