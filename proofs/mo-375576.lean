import OMAStatements.S_mo_375576
import Mathlib

open OMA.S_mo_375576 in
lemma OMA_mo375576_top (A : Type) [CommRing A] (u : Aˣ) (h : IsUnit ((u : A) ^ 2 - 1)) :
    N A = ⊤ := by
  rw [eq_top_iff]
  intro x _
  apply AddSubgroup.subset_closure
  obtain ⟨v, hv⟩ := h
  refine ⟨u, ↑v⁻¹ * x, ?_⟩
  have h1 : ((u : A) ^ 2 - 1) * (↑v⁻¹ : A) = 1 := by rw [← hv]; exact v.mul_inv
  linear_combination (-x) * h1

lemma OMA_mo375576_field (F : Type) [Field F] (a b c d : F)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ e : F, e ≠ 0 ∧ e ^ 2 - 1 ≠ 0 := by
  by_contra hne
  push_neg at hne
  have key : ∀ x : F, x = 0 ∨ x = 1 ∨ x = -1 := by
    intro x
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      have h2 := hne x hx
      have h3 : (x - 1) * (x + 1) = 0 := by linear_combination h2
      rcases mul_eq_zero.mp h3 with h4 | h4
      · left; linear_combination h4
      · right; linear_combination h4
  rcases key a with ha | ha | ha <;> rcases key b with hb | hb | hb <;>
    rcases key c with hc | hc | hc <;> rcases key d with hd | hd | hd <;>
    subst ha hb hc hd <;>
    first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl had | exact absurd rfl hbc | exact absurd rfl hbd | exact absurd rfl hcd

open OMA.S_mo_375576 in
theorem OMA.solution : type_of% @OMA.S_mo_375576.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro A _ ⟨u, hu⟩
    exact OMA_mo375576_top A u hu
  · intro A _ _ h
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd⟩ := h
    obtain ⟨e, he0, he1⟩ := OMA_mo375576_field _ a b c d hab hac had hbc hbd hcd
    obtain ⟨u0, rfl⟩ := IsLocalRing.residue_surjective e
    have hu : IsUnit u0 := (IsLocalRing.residue_ne_zero_iff_isUnit u0).mp he0
    have hu2 : IsUnit (u0 ^ 2 - 1) := by
      apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
      simpa using he1
    obtain ⟨u, rfl⟩ := hu
    exact OMA_mo375576_top A u hu2
  · rw [eq_bot_iff]
    apply (AddSubgroup.closure_le _).mpr
    rintro x ⟨u, a, rfl⟩
    have h : ∀ (u : (ZMod 3)ˣ) (a : ZMod 3), (u : ZMod 3) ^ 2 * a - a = 0 := by decide
    exact h u a
  · rw [eq_bot_iff]
    apply (AddSubgroup.closure_le _).mpr
    rintro x ⟨u, a, rfl⟩
    have h : ∀ (u : (ZMod 2)ˣ) (a : ZMod 2), (u : ZMod 2) ^ 2 * a - a = 0 := by decide
    exact h u a
