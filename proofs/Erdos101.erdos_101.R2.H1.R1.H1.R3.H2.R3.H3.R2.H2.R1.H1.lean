import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R2_H2_R1
import Mathlib

open EuclideanGeometry Finset
open scoped Classical

private lemma induced_deletion_core (η : ℝ) (hη : 0 < η) (n : ℕ) (V : Finset ℝ²)
    (E : Finset (ℝ² × ℝ²)) (hVn : V.card ≤ n)
    (hsym : ∀ p q, (p, q) ∈ E → (q, p) ∈ E)
    (hEcard : η * (n : ℝ) ^ 2 ≤ (E.card : ℝ)) :
    ∀ k : ℕ, ∀ U : Finset ℝ², U.card = k → U ⊆ V →
      (E.card : ℝ) - (η / 2) * (n : ℝ) * ((V.card : ℝ) - (U.card : ℝ)) ≤
        ((E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)).card : ℝ) →
      ∃ U' ⊆ V,
        let E' := E.filter (fun e => e.1 ∈ U' ∧ e.2 ∈ U')
        (η / 2) * (n : ℝ) ^ 2 ≤ (E'.card : ℝ) ∧
        ∀ v ∈ U', (η / 4) * (n : ℝ) ≤ ((E'.filter (fun e => e.1 = v)).card : ℝ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro U hUk hUV hInv
    let EU := E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)
    by_cases hdeg : ∀ v ∈ U, (η / 4) * (n : ℝ) ≤ ((EU.filter (fun e => e.1 = v)).card : ℝ)
    · refine ⟨U, hUV, ?_, hdeg⟩
      have hVU_le_n : (V.card : ℝ) - (U.card : ℝ) ≤ (n : ℝ) := by
        have hV_real : (V.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hVn
        have hU_nonneg : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
        linarith
      have hsub_le : (η / 2) * (n : ℝ) * ((V.card : ℝ) - (U.card : ℝ)) ≤ (η / 2) * (n : ℝ) ^ 2 := by
        have hpos : 0 ≤ (η / 2) * (n : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left hVU_le_n hpos
        linarith [show (η / 2) * (n : ℝ) * (n : ℝ) = (η / 2) * (n : ℝ) ^ 2 by ring]
      change (η / 2) * (n : ℝ) ^ 2 ≤ (EU.card : ℝ)
      change (E.card : ℝ) - (η / 2) * (n : ℝ) * ((V.card : ℝ) - (U.card : ℝ)) ≤ (EU.card : ℝ) at hInv
      linarith
    · simp only [not_forall] at hdeg
      obtain ⟨v, hvU, hv_not⟩ := hdeg
      have hv_lt : ((EU.filter (fun e => e.1 = v)).card : ℝ) < (η / 4) * (n : ℝ) :=
        lt_of_not_ge hv_not
      let U₁ := U.erase v
      have hU1_sub : U₁ ⊆ V := (Finset.erase_subset v U).trans hUV
      have hU_pos : 1 ≤ U.card := Finset.one_le_card.mpr ⟨v, hvU⟩
      have hU1_card : U₁.card = k - 1 := by
        rw [← hUk]
        exact Finset.card_erase_of_mem hvU
      have hk_lt : k - 1 < k := by
        have hk_pos : 1 ≤ k := hUk ▸ hU_pos
        omega
      let EU₁ := E.filter (fun e => e.1 ∈ U₁ ∧ e.2 ∈ U₁)
      let F₁ := EU.filter (fun e => e.1 = v)
      let F₂ := EU.filter (fun e => e.2 = v)
      have hEU_cov : EU ⊆ EU₁ ∪ (F₁ ∪ F₂) := by
        intro e he
        simp only [EU, Finset.mem_filter] at he
        by_cases h1 : e.1 = v
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr he, h1⟩))
        · by_cases h2 : e.2 = v
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr he, h2⟩))
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨he.1, Finset.mem_erase.mpr ⟨h1, he.2.1⟩, Finset.mem_erase.mpr ⟨h2, he.2.2⟩⟩)
      have hF2_le_F1 : F₂.card ≤ F₁.card := by
        refine Finset.card_le_card_of_injOn Prod.swap ?_ ?_
        · intro e he
          simp only [Finset.mem_coe, F₂, F₁, EU, Finset.mem_filter] at he ⊢
          exact ⟨⟨hsym e.1 e.2 he.1.1, he.1.2.2, he.1.2.1⟩, he.2⟩
        · intro a _ b _ hab
          exact Prod.swap_injective hab
      have hcard_step : EU.card ≤ EU₁.card + 2 * F₁.card := by
        calc
          EU.card ≤ (EU₁ ∪ (F₁ ∪ F₂)).card := Finset.card_le_card hEU_cov
          _ ≤ EU₁.card + (F₁ ∪ F₂).card := Finset.card_union_le _ _
          _ ≤ EU₁.card + (F₁.card + F₂.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ ≤ EU₁.card + (F₁.card + F₁.card) := by omega
          _ = EU₁.card + 2 * F₁.card := by omega
      have hcard_real : (EU.card : ℝ) ≤ (EU₁.card : ℝ) + 2 * (F₁.card : ℝ) := by
        exact_mod_cast hcard_step
      have hU1_real : (U₁.card : ℝ) = (U.card : ℝ) - 1 := by
        have h1 : U₁.card + 1 = U.card := by
          have := Finset.card_erase_of_mem hvU
          omega
        have h2 : ((U₁.card + 1 : ℕ) : ℝ) = (U.card : ℝ) := by exact_mod_cast h1
        push_cast at h2
        linarith
      have hInv₁ : (E.card : ℝ) - (η / 2) * (n : ℝ) * ((V.card : ℝ) - (U₁.card : ℝ)) ≤
          (EU₁.card : ℝ) := by
        change (E.card : ℝ) - (η / 2) * (n : ℝ) * ((V.card : ℝ) - (U.card : ℝ)) ≤ (EU.card : ℝ) at hInv
        change ((F₁.card : ℝ)) < (η / 4) * (n : ℝ) at hv_lt
        have hstep : (η / 2) * (n : ℝ) * ((V.card : ℝ) - (U₁.card : ℝ)) =
            (η / 2) * (n : ℝ) * ((V.card : ℝ) - (U.card : ℝ)) + (η / 2) * (n : ℝ) := by
          rw [hU1_real]
          ring
        linarith
      exact ih (k - 1) hk_lt U₁ hU1_card hU1_sub hInv₁

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R2_H2_R1.H1 := by
  intro η hη n V E hVn hEoff hsym hEcard
  have hEV : E.filter (fun e => e.1 ∈ V ∧ e.2 ∈ V) = E := by
    apply Finset.filter_true_of_mem
    intro e he
    have hoff := Finset.mem_offDiag.mp (hEoff he)
    exact ⟨hoff.1, hoff.2.1⟩
  refine induced_deletion_core η hη n V E hVn hsym hEcard V.card V rfl (Finset.Subset.refl V) ?_
  rw [hEV, sub_self, mul_zero, sub_zero]
