import OMAReductions.R_InverseGalois_inverse_galois_problem_R1
import Mathlib

/-! Proof of InverseGalois.inverse_galois_problem.R1.H1.
Discharges subsingleton groups via `ℚ / ℚ`, and embeds any nontrivial finite group `G` via
Cayley's theorem into `Equiv.Perm (Fin (Fintype.card G))`, transferring `f.Gal` to `G`. -/

open InverseGalois

theorem OMA.solution : OMA.R_InverseGalois_inverse_galois_problem_R1.H1 := by
  intro h G _ _
  by_cases hsub : Subsingleton G
  · have hQsub : Subsingleton (ℚ ≃ₐ[ℚ] ℚ) :=
      ⟨fun σ τ => AlgEquiv.ext fun q => by
        rw [show σ q = q by simpa using σ.commutes q,
            show τ q = q by simpa using τ.commutes q]⟩
    refine ⟨⟨{
      L := ℚ
      to_field := inferInstance
      to_algebra := Algebra.id ℚ
      to_isGalois := inferInstance
      iso := {
        toFun := fun _ => 1
        invFun := fun _ => 1
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        map_mul' := fun _ _ => by simp
      }
    }⟩⟩
  · have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
    let n := Fintype.card G
    have hn : 2 ≤ n := by
      have : 1 < Fintype.card G := Fintype.one_lt_card
      omega
    let e : G ≃ Fin n := Fintype.equivFin G
    let φ : G →* Equiv.Perm (Fin n) := {
      toFun := fun g => e.permCongr (MulAction.toPermHom G G g)
      map_one' := by ext i; simp
      map_mul' := fun g₁ g₂ => by ext i; simp [mul_assoc]
    }
    have hφ : Function.Injective φ := by
      intro g₁ g₂ heq
      have h1 : MulAction.toPermHom G G g₁ = MulAction.toPermHom G G g₂ :=
        e.permCongr.injective heq
      simpa using Equiv.congr_fun h1 1
    let H : Subgroup (Equiv.Perm (Fin n)) := φ.range
    let eGH : G ≃* H := MonoidHom.ofInjective hφ
    have hH : Nontrivial H := by
      obtain ⟨a, b, hab⟩ := ‹Nontrivial G›
      exact ⟨⟨eGH a, eGH b, fun he => hab (eGH.injective he)⟩⟩
    obtain ⟨f, hf_sep, ⟨eHf⟩⟩ := h n H hn hH
    have hgal : IsGalois ℚ f.SplittingField := @IsGalois.of_separable_splitting_field ℚ _ f.SplittingField _ _ f (Polynomial.IsSplittingField.splittingField f) hf_sep
    exact ⟨⟨{
      L := f.SplittingField
      to_field := inferInstance
      to_algebra := inferInstance
      to_isGalois := hgal
      iso := eGH.trans eHf
    }⟩⟩
