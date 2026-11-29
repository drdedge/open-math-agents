import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R3

/-!
# Proof of `Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R1.H3.R3.H1`

First-moment averaging over uniform 3-colorings `c : S → Fin 3` (via fiber bijection across
the 27 color triples on three distinct vertices) extracts a rainbow subfamily `F₀ ⊆ F` of size
`≥ (η₁ / 27) * S.card ^ 2`. Iterative low-degree vertex peeling across `V ⊆ Finset.univ`
then extracts `U ⊆ F₀` of size `≥ (η₁ / 54) * S.card ^ 2` with minimum degree
`≥ (η₁ / 54) * S.card` in all three coordinates.
-/

namespace OMA.RainbowTripleCore

open Finset
open scoped Classical BigOperators

private lemma rainbow_fiber_eq {α : Type*} [Fintype α] [DecidableEq α]
    {a b d : α} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (u : Fin 3 × Fin 3 × Fin 3) :
    ((Finset.univ : Finset (α → Fin 3)).filter
      (fun c => (c a, c b, c d) = u)).card =
    ((Finset.univ : Finset (α → Fin 3)).filter
      (fun c => c a = 0 ∧ c b = 1 ∧ c d = 2)).card := by
  let shift : (α → Fin 3) → (α → Fin 3) := fun c x =>
    if x = a then c x + u.1
    else if x = b then c x + (u.2.1 - 1)
    else if x = d then c x + (u.2.2 - 2)
    else c x
  let unshift : (α → Fin 3) → (α → Fin 3) := fun c x =>
    if x = a then c x - u.1
    else if x = b then c x - (u.2.1 - 1)
    else if x = d then c x - (u.2.2 - 2)
    else c x
  symm
  refine Finset.card_bij (fun c _ => shift c) ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter] at hc ⊢
    rcases hc with ⟨_, h0, h1, h2⟩
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [shift]
    simp [hab.symm, had.symm, hbd.symm, h0, h1, h2]
  · intro c₁ _ c₂ _ heq
    funext x
    have hx := congrFun heq x
    dsimp [shift] at hx
    by_cases hxa : x = a
    · simp only [if_pos hxa] at hx; exact add_right_cancel hx
    by_cases hxb : x = b
    · simp only [if_neg hxa, if_pos hxb] at hx; exact add_right_cancel hx
    by_cases hxd : x = d
    · simp only [if_neg hxa, if_neg hxb, if_pos hxd] at hx; exact add_right_cancel hx
    simp only [if_neg hxa, if_neg hxb, if_neg hxd] at hx
    exact hx
  · intro ψ hψ
    rw [Finset.mem_filter] at hψ
    have hu := hψ.2
    have ha : ψ a = u.1 := congrArg Prod.fst hu
    have hb : ψ b = u.2.1 := congrArg (fun t => t.2.1) hu
    have hd : ψ d = u.2.2 := congrArg (fun t => t.2.2) hu
    refine ⟨unshift ψ, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · dsimp [unshift]; simp [ha]
      · dsimp [unshift]; simp [hab.symm, hb]
      · dsimp [unshift]; simp [had.symm, hbd.symm, hd]
    · funext x
      dsimp [shift, unshift]
      by_cases hxa : x = a
      · simp only [if_pos hxa, sub_add_cancel]
      by_cases hxb : x = b
      · simp only [if_neg hxa, if_pos hxb, sub_add_cancel]
      by_cases hxd : x = d
      · simp only [if_neg hxa, if_neg hxb, if_pos hxd, sub_add_cancel]
      simp only [if_neg hxa, if_neg hxb, if_neg hxd]

private lemma exists_rainbow_coloring {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (α × α × α))
    (hdist : ∀ e ∈ F, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2) :
    ∃ c : α → Fin 3,
      F.card ≤ 27 * (F.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card := by
  let Ω : Finset (α → Fin 3) := Finset.univ
  let good : (α → Fin 3) → α × α × α → Prop :=
    fun c e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2
  have hpoint (e : α × α × α) (he : e ∈ F) :
      27 * (Ω.filter (fun c => good c e)).card = Ω.card := by
    obtain ⟨hab, had, hbd⟩ := hdist e he
    have hpart : Ω.card = ∑ u : Fin 3 × Fin 3 × Fin 3,
        (Ω.filter (fun c => (c e.1, c e.2.1, c e.2.2) = u)).card := by
      simpa [Ω] using (Finset.card_eq_sum_card_fiberwise
        (f := fun c : α → Fin 3 => (c e.1, c e.2.1, c e.2.2))
        (s := Ω) (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
    have hcongr : ∑ u : Fin 3 × Fin 3 × Fin 3,
        (Ω.filter (fun c => (c e.1, c e.2.1, c e.2.2) = u)).card =
        ∑ _u : Fin 3 × Fin 3 × Fin 3, (Ω.filter (fun c => good c e)).card :=
      Finset.sum_congr rfl fun u _ => rainbow_fiber_eq hab had hbd u
    have hcard27 : (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).card = 27 := by decide
    rw [hpart, hcongr, Finset.sum_const, smul_eq_mul, hcard27]
  have hdc : ∑ c ∈ Ω, (F.filter (fun e => good c e)).card =
      ∑ e ∈ F, (Ω.filter (fun c => good c e)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow good
  have hsum : 27 * ∑ c ∈ Ω, (F.filter (fun e => good c e)).card = F.card * Ω.card := by
    rw [hdc, Finset.mul_sum, Finset.sum_congr rfl hpoint, Finset.sum_const, smul_eq_mul]
  have hΩ_ne : Ω.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨c₀, _, hmax⟩ := Ω.exists_max_image (fun c => (F.filter (fun e => good c e)).card) hΩ_ne
  have hΩ_pos : 0 < Ω.card := Finset.card_pos.mpr hΩ_ne
  have hle : F.card * Ω.card ≤ Ω.card * (27 * (F.filter (fun e => good c₀ e)).card) := by
    calc
      F.card * Ω.card = 27 * ∑ c ∈ Ω, (F.filter (fun e => good c e)).card := hsum.symm
      _ ≤ 27 * ∑ _c ∈ Ω, (F.filter (fun e => good c₀ e)).card :=
        Nat.mul_le_mul_left 27 (Finset.sum_le_sum fun c hc => hmax c hc)
      _ = Ω.card * (27 * (F.filter (fun e => good c₀ e)).card) := by
        rw [Finset.sum_const, smul_eq_mul]; ring
  rw [mul_comm F.card Ω.card] at hle
  exact ⟨c₀, Nat.le_of_mul_le_mul_left hle hΩ_pos⟩

private lemma peel_triple {α : Type*} [Fintype α] [DecidableEq α]
    (τ : ℝ) (c : α → Fin 3) (F₀ : Finset (α × α × α))
    (hcol : ∀ e ∈ F₀, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) :
    ∀ k : ℕ, ∀ (V : Finset α) (U : Finset (α × α × α)),
      V.card = k → U ⊆ F₀ →
      (∀ e ∈ U, e.1 ∈ V ∧ e.2.1 ∈ V ∧ e.2.2 ∈ V) →
      2 * τ * (Fintype.card α : ℝ) ^ 2 ≤
        (U.card : ℝ) + ((Fintype.card α - V.card : ℕ) : ℝ) * (τ * (Fintype.card α : ℝ)) →
      ∃ U' ⊆ F₀, τ * (Fintype.card α : ℝ) ^ 2 ≤ (U'.card : ℝ) ∧
        ∀ e ∈ U',
          τ * (Fintype.card α : ℝ) ≤ ((U'.filter (fun f => f.1 = e.1)).card : ℝ) ∧
          τ * (Fintype.card α : ℝ) ≤ ((U'.filter (fun f => f.2.1 = e.2.1)).card : ℝ) ∧
          τ * (Fintype.card α : ℝ) ≤ ((U'.filter (fun f => f.2.2 = e.2.2)).card : ℝ)
  | 0, V, U, hk, hUF, hUV, hinv => by
      have hV0 : V = ∅ := Finset.card_eq_zero.mp hk
      subst hV0
      refine ⟨U, hUF, ?_, ?_⟩
      · simp only [Finset.card_empty, Nat.sub_zero] at hinv
        nlinarith
      · intro e he
        exfalso
        exact Finset.notMem_empty _ (hUV e he).1
  | k + 1, V, U, hk, hUF, hUV, hinv => by
      let deg_ok : (α × α × α) → Prop := fun e =>
        τ * (Fintype.card α : ℝ) ≤ ((U.filter (fun f => f.1 = e.1)).card : ℝ) ∧
        τ * (Fintype.card α : ℝ) ≤ ((U.filter (fun f => f.2.1 = e.2.1)).card : ℝ) ∧
        τ * (Fintype.card α : ℝ) ≤ ((U.filter (fun f => f.2.2 = e.2.2)).card : ℝ)
      by_cases hgood : ∀ e ∈ U, deg_ok e
      · refine ⟨U, hUF, ?_, hgood⟩
        have hsub_le : ((Fintype.card α - V.card : ℕ) : ℝ) ≤ (Fintype.card α : ℝ) := by
          exact_mod_cast Nat.sub_le (Fintype.card α) V.card
        by_cases hτ : 0 ≤ τ
        · have hmul_le : ((Fintype.card α - V.card : ℕ) : ℝ) * (τ * (Fintype.card α : ℝ)) ≤
              (Fintype.card α : ℝ) * (τ * (Fintype.card α : ℝ)) :=
            mul_le_mul_of_nonneg_right hsub_le (by positivity)
          nlinarith
        · nlinarith [sq_nonneg (Fintype.card α : ℝ)]
      · simp only [not_forall] at hgood
        rcases hgood with ⟨e, heU, hnot⟩
        dsimp only [deg_ok] at hnot
        have hVle : V.card ≤ Fintype.card α := V.card_le_univ
        have hex_bad : ∃ v ∈ V, ∃ i : Fin 3, c v = i ∧
            ((U.filter (fun f =>
              (if i = 0 then f.1 else if i = 1 then f.2.1 else f.2.2) = v)).card : ℝ) <
              τ * (Fintype.card α : ℝ) := by
          obtain ⟨hc0, hc1, hc2⟩ := hcol e (hUF heU)
          obtain ⟨hv0, hv1, hv2⟩ := hUV e heU
          by_cases h0 : τ * (Fintype.card α : ℝ) ≤ ((U.filter (fun f => f.1 = e.1)).card : ℝ)
          · by_cases h1 : τ * (Fintype.card α : ℝ) ≤ ((U.filter (fun f => f.2.1 = e.2.1)).card : ℝ)
            · have h2 : ((U.filter (fun f => f.2.2 = e.2.2)).card : ℝ) < τ * (Fintype.card α : ℝ) := by
                by_contra hge; exact hnot ⟨h0, h1, not_lt.mp hge⟩
              exact ⟨e.2.2, hv2, 2, hc2, by simpa using h2⟩
            · exact ⟨e.2.1, hv1, 1, hc1, by simpa using lt_of_not_ge h1⟩
          · exact ⟨e.1, hv0, 0, hc0, by simpa using lt_of_not_ge h0⟩
        rcases hex_bad with ⟨v, hvV, i, hcv, hlt⟩
        let slot : (α × α × α) → α := fun f =>
          if i = 0 then f.1 else if i = 1 then f.2.1 else f.2.2
        let V₁ := V.erase v
        let U₁ := U.filter (fun f => slot f ≠ v)
        have hk1 : V₁.card = k := by
          rw [Finset.card_erase_of_mem hvV, hk]
          omega
        have hsub_eq : Fintype.card α - V₁.card = (Fintype.card α - V.card) + 1 := by omega
        have hsplit : (U.filter (fun f => slot f = v)).card + U₁.card = U.card :=
          Finset.card_filter_add_card_filter_not (fun f => slot f = v)
        have hU1V1 : ∀ f ∈ U₁, f.1 ∈ V₁ ∧ f.2.1 ∈ V₁ ∧ f.2.2 ∈ V₁ := by
          intro f hf
          obtain ⟨hfU, hne_slot⟩ := Finset.mem_filter.mp hf
          obtain ⟨hf0, hf1, hf2⟩ := hUV f hfU
          obtain ⟨c0, c1, c2⟩ := hcol f (hUF hfU)
          have ne0 : f.1 ≠ v := by
            rintro rfl
            have hi : i = 0 := by rw [← hcv, c0]
            exact hne_slot (by dsimp [slot]; simp [hi])
          have ne1 : f.2.1 ≠ v := by
            rintro rfl
            have hi : i = 1 := by rw [← hcv, c1]
            exact hne_slot (by dsimp [slot]; simp [hi])
          have ne2 : f.2.2 ≠ v := by
            rintro rfl
            have hi : i = 2 := by rw [← hcv, c2]
            exact hne_slot (by dsimp [slot]; simp [hi])
          exact ⟨Finset.mem_erase.mpr ⟨ne0, hf0⟩, Finset.mem_erase.mpr ⟨ne1, hf1⟩,
            Finset.mem_erase.mpr ⟨ne2, hf2⟩⟩
        have hinv1 : 2 * τ * (Fintype.card α : ℝ) ^ 2 ≤
            (U₁.card : ℝ) + ((Fintype.card α - V₁.card : ℕ) : ℝ) * (τ * (Fintype.card α : ℝ)) := by
          have hspR : (U.card : ℝ) = ((U.filter (fun f => slot f = v)).card : ℝ) + (U₁.card : ℝ) := by
            exact_mod_cast hsplit.symm
          have hlt_slot : ((U.filter (fun f => slot f = v)).card : ℝ) < τ * (Fintype.card α : ℝ) := hlt
          have hsubR : ((Fintype.card α - V₁.card : ℕ) : ℝ) =
              ((Fintype.card α - V.card : ℕ) : ℝ) + 1 := by exact_mod_cast hsub_eq
          have hmul_step : ((Fintype.card α - V₁.card : ℕ) : ℝ) * (τ * (Fintype.card α : ℝ)) =
              ((Fintype.card α - V.card : ℕ) : ℝ) * (τ * (Fintype.card α : ℝ)) +
                τ * (Fintype.card α : ℝ) := by
            rw [hsubR]
            ring
          linarith
        exact peel_triple τ c F₀ hcol k V₁ U₁ hk1 ((Finset.filter_subset _ U).trans hUF) hU1V1 hinv1

end OMA.RainbowTripleCore

open Finset in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R3.H1 := by
  intro η₁ hη₁ S F hF hdist
  obtain ⟨c, hc⟩ := OMA.RainbowTripleCore.exists_rainbow_coloring F hdist
  let F₀ := F.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)
  have hF₀_card : (η₁ / 27) * (S.card : ℝ) ^ 2 ≤ (F₀.card : ℝ) := by
    have hcR : (F.card : ℝ) ≤ 27 * (F₀.card : ℝ) := by exact_mod_cast hc
    linarith
  have hcardS : Fintype.card S = S.card := Fintype.card_coe S
  have hinv0 : 2 * (η₁ / 54) * (Fintype.card S : ℝ) ^ 2 ≤
      (F₀.card : ℝ) + ((Fintype.card S - (Finset.univ : Finset S).card : ℕ) : ℝ) *
        ((η₁ / 54) * (Fintype.card S : ℝ)) := by
    rw [Finset.card_univ, Nat.sub_self, hcardS]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    linarith
  obtain ⟨U, hUF₀, hU_card, hU_deg⟩ :=
    OMA.RainbowTripleCore.peel_triple (η₁ / 54) c F₀
      (fun e he => (Finset.mem_filter.mp he).2)
      (Finset.univ : Finset S).card Finset.univ F₀ rfl (Finset.Subset.refl _)
      (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _⟩)
      hinv0
  rw [hcardS] at hU_card hU_deg
  exact ⟨U, hUF₀.trans (Finset.filter_subset _ F), hU_card,
    ⟨c, fun e he => (Finset.mem_filter.mp (hUF₀ he)).2⟩, hU_deg⟩
