import OMAStatements.S_arxiv_2009_14400
import Mathlib.Tactic

namespace Proof_arxiv_2009_14400

open OMA.S_arxiv_2009_14400

def toCosetMap {R G V W : Type*} [CommRing R] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (H : Subgroup G) (ρ : Representation R G V) (σ : Representation R G W)
    (f : Representation.IntertwiningMap (ρ.comp H.subtype) (σ.comp H.subtype)) :
    G ⧸ H → (V →ₗ[R] W) := fun q =>
  Quotient.liftOn q (fun g => σ g ∘ₗ f.toLinearMap ∘ₗ ρ g⁻¹) (by
    intro a b hab
    have hab' : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
    let h : H := ⟨a⁻¹ * b, hab'⟩
    have hb : b = a * h.1 := by simp [h]
    have hcomp : σ h.1 ∘ₗ f.toLinearMap = f.toLinearMap ∘ₗ ρ h.1 :=
      (f.isIntertwining' h).symm
    ext x
    simp only [LinearMap.comp_apply]
    have hσ : σ b = σ a * σ h.1 := by rw [hb, map_mul]
    have hρ : ρ b⁻¹ = ρ h.1⁻¹ * ρ a⁻¹ := by rw [hb, mul_inv_rev, map_mul]
    calc (σ a) (f.toLinearMap ((ρ a⁻¹) x))
        = (σ a) (f.toLinearMap ((ρ h.1) ((ρ h.1⁻¹) ((ρ a⁻¹) x)))) := by
          congr 2
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      _ = (σ a) ((σ h.1) (f.toLinearMap ((ρ h.1⁻¹) ((ρ a⁻¹) x)))) := by
          congr 1
          exact (LinearMap.congr_fun hcomp _).symm
      _ = (σ b) (f.toLinearMap ((ρ b⁻¹) x)) := by
          rw [hσ, hρ]
          rfl)

lemma toCosetMap_mk {R G V W : Type*} [CommRing R] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (H : Subgroup G) (ρ : Representation R G V) (σ : Representation R G W)
    (f : Representation.IntertwiningMap (ρ.comp H.subtype) (σ.comp H.subtype)) (g : G) :
    toCosetMap H ρ σ f (QuotientGroup.mk g) = σ g ∘ₗ f.toLinearMap ∘ₗ ρ g⁻¹ := rfl

lemma toCosetMap_mem {R G V W : Type*} [CommRing R] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (H : Subgroup G) (ρ : Representation R G V) (σ : Representation R G W)
    (f : Representation.IntertwiningMap (ρ.comp H.subtype) (σ.comp H.subtype)) :
    toCosetMap H ρ σ f ∈ CosetMaps H ρ σ := by
  intro g t x
  rw [toCosetMap_mk, toCosetMap_mk]
  simp only [LinearMap.comp_apply, mul_inv_rev, map_mul, Module.End.mul_apply]
  have hid : ρ t⁻¹ (ρ g⁻¹ (ρ g x)) = ρ t⁻¹ x := by
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
      mul_assoc, inv_mul_cancel, mul_one]
  rw [hid]

def fromCosetMap {R G V W : Type*} [CommRing R] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (H : Subgroup G) (ρ : Representation R G V) (σ : Representation R G W)
    (F : CosetMaps H ρ σ) :
    Representation.IntertwiningMap (ρ.comp H.subtype) (σ.comp H.subtype) where
  toLinearMap := F.1 (QuotientGroup.mk 1)
  isIntertwining' h := by
    ext x
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype]
    have heq : (QuotientGroup.mk (h.1 * 1) : G ⧸ H) = QuotientGroup.mk 1 := by
      rw [mul_one]
      exact QuotientGroup.eq.mpr (by simp [h.2])
    have hprop := F.2 h.1 1 x
    rw [heq] at hprop
    exact hprop

end Proof_arxiv_2009_14400

open Proof_arxiv_2009_14400 OMA.S_arxiv_2009_14400

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_14400.main := by
  intro R G V W _ _ _ _ _ _ H ρ σ
  refine ⟨{
    toFun := fun f => ⟨toCosetMap H ρ σ f, toCosetMap_mem H ρ σ f⟩
    invFun := fromCosetMap H ρ σ
    map_add' := fun f₁ f₂ => by
      ext q x
      refine Quotient.inductionOn q fun g => ?_
      change (toCosetMap H ρ σ (f₁ + f₂) (QuotientGroup.mk g)) x =
        (toCosetMap H ρ σ f₁ (QuotientGroup.mk g)) x +
          (toCosetMap H ρ σ f₂ (QuotientGroup.mk g)) x
      rw [toCosetMap_mk, toCosetMap_mk, toCosetMap_mk]
      simp [LinearMap.comp_apply, map_add]
    map_smul' := fun c f => by
      ext q x
      refine Quotient.inductionOn q fun g => ?_
      change (toCosetMap H ρ σ (c • f) (QuotientGroup.mk g)) x =
        c • (toCosetMap H ρ σ f (QuotientGroup.mk g)) x
      rw [toCosetMap_mk, toCosetMap_mk]
      simp [LinearMap.comp_apply, map_smul]
    left_inv := fun f => by
      ext x
      change (toCosetMap H ρ σ f (QuotientGroup.mk 1)) x = f x
      rw [toCosetMap_mk]
      simp [LinearMap.comp_apply]
    right_inv := fun F => by
      ext q x
      refine Quotient.inductionOn q fun g => ?_
      change (toCosetMap H ρ σ (fromCosetMap H ρ σ F) (QuotientGroup.mk g)) x =
        (F.1 (QuotientGroup.mk g)) x
      rw [toCosetMap_mk]
      simp only [LinearMap.comp_apply, fromCosetMap]
      have hprop := F.2 g 1 (ρ g⁻¹ x)
      rw [mul_one] at hprop
      rw [← hprop]
      have hid : ρ g (ρ g⁻¹ x) = x := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      rw [hid]
  }, fun f x => by
    change (toCosetMap H ρ σ f (QuotientGroup.mk 1)) x = f x
    rw [toCosetMap_mk]
    simp [LinearMap.comp_apply]⟩
