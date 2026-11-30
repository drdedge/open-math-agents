import OMAReductions.R_opg_diagonal_ramsey_numbers_R1
import Mathlib

/-! Proof of opg-diagonal-ramsey-numbers.R1.H1.
Proves finite off-diagonal Ramsey's theorem by Erdős–Szekeres induction to establish
`1 ≤ diagonalRamsey k` for all `k ≥ 1`, then transfers the logarithmic Cauchy criterion
to convergence of `R(k,k)^(1/k) = exp (log R(k,k) / k)`. -/

open Filter Topology OMA.S_opg_diagonal_ramsey_numbers

private lemma top_isContained_of_inj {a N : ℕ} {C : SimpleGraph (Fin N)}
    (f : Fin a → Fin N) (hf : Function.Injective f)
    (hadj : ∀ i j, i ≠ j → C.Adj (f i) (f j)) :
    (⊤ : SimpleGraph (Fin a)).IsContained C :=
  ⟨⟨⟨f, fun {_ _} h => hadj _ _ h⟩, hf⟩⟩

private lemma finite_ramsey :
    ∀ s a b : ℕ, a + b = s →
      ∃ N : ℕ, ∀ C : SimpleGraph (Fin N),
        (⊤ : SimpleGraph (Fin a)).IsContained C ∨
        (⊤ : SimpleGraph (Fin b)).IsContained Cᶜ := by
  classical
  intro s
  induction s with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    subst ha
    exact ⟨0, fun _ => Or.inl (top_isContained_of_inj Fin.elim0 (fun i => i.elim0) (fun i => i.elim0))⟩
  | succ s ih =>
    intro a b hab
    cases a with
    | zero =>
      exact ⟨0, fun _ => Or.inl (top_isContained_of_inj Fin.elim0 (fun i => i.elim0) (fun i => i.elim0))⟩
    | succ a =>
      cases b with
      | zero =>
        exact ⟨0, fun _ => Or.inr (top_isContained_of_inj Fin.elim0 (fun i => i.elim0) (fun i => i.elim0))⟩
      | succ b =>
        obtain ⟨N₁, hN₁⟩ := ih a (b + 1) (by omega)
        obtain ⟨N₂, hN₂⟩ := ih (a + 1) b (by omega)
        refine ⟨N₁ + N₂ + 1, fun C => ?_⟩
        let v₀ : Fin (N₁ + N₂ + 1) := ⟨0, by omega⟩
        let rest : Finset (Fin (N₁ + N₂ + 1)) := Finset.univ.erase v₀
        let S₁ : Finset (Fin (N₁ + N₂ + 1)) := rest.filter (fun v => C.Adj v₀ v)
        let S₂ : Finset (Fin (N₁ + N₂ + 1)) := rest.filter (fun v => ¬ C.Adj v₀ v)
        have hcard_rest : rest.card = N₁ + N₂ := by
          simp [rest]
        have hsum_card : S₁.card + S₂.card = N₁ + N₂ :=
          (Finset.card_filter_add_card_filter_not (s := rest) (fun v => C.Adj v₀ v)).trans hcard_rest
        by_cases h1 : N₁ ≤ S₁.card
        · let e₁ : Fin S₁.card ≃ S₁ := S₁.equivFin.symm
          let ι : Fin N₁ → Fin (N₁ + N₂ + 1) := fun i => (e₁ ⟨i.1, lt_of_lt_of_le i.2 h1⟩).1
          have hι_inj : Function.Injective ι := by
            intro i j hij
            have hsub : e₁ ⟨i.1, lt_of_lt_of_le i.2 h1⟩ = e₁ ⟨j.1, lt_of_lt_of_le j.2 h1⟩ :=
              Subtype.ext hij
            have := e₁.injective hsub
            exact Fin.ext (Fin.mk.inj this)
          have hι_adj : ∀ i : Fin N₁, C.Adj v₀ (ι i) := fun i =>
            (Finset.mem_filter.mp (e₁ ⟨i.1, lt_of_lt_of_le i.2 h1⟩).2).2
          have hι_ne : ∀ i : Fin N₁, ι i ≠ v₀ := fun i =>
            (Finset.mem_erase.mp (Finset.mem_filter.mp (e₁ ⟨i.1, lt_of_lt_of_le i.2 h1⟩).2).1).1
          rcases hN₁ (C.comap ι) with ⟨⟨c⟩⟩ | ⟨⟨c⟩⟩
          · left
            let f : Fin (a + 1) → Fin (N₁ + N₂ + 1) :=
              Fin.cases v₀ (fun i => ι (c.toHom i))
            refine top_isContained_of_inj f ?_ ?_
            · intro i j
              refine Fin.cases ?_ (fun i' => ?_) i
              · refine Fin.cases (fun _ => rfl) (fun j' h => ?_) j
                exact absurd h.symm (hι_ne (c.toHom j'))
              · refine Fin.cases (fun h => ?_) (fun j' h => ?_) j
                · exact absurd h (hι_ne (c.toHom i'))
                · exact congrArg Fin.succ (c.injective (hι_inj h))
            · intro i j
              refine Fin.cases ?_ (fun i' => ?_) i
              · refine Fin.cases (fun h => absurd rfl h) (fun j' _ => ?_) j
                exact hι_adj (c.toHom j')
              · refine Fin.cases (fun _ => ?_) (fun j' h => ?_) j
                · exact (hι_adj (c.toHom i')).symm
                · have hne : i' ≠ j' := fun heq => h (congrArg Fin.succ heq)
                  exact c.toHom.map_rel hne
          · right
            refine top_isContained_of_inj (fun i => ι (c.toHom i))
              (hι_inj.comp c.injective) (fun i j hij => ?_)
            have hrel := c.toHom.map_rel hij
            exact ⟨fun heq => hij (c.injective (hι_inj heq)), hrel.2⟩
        · have h2 : N₂ ≤ S₂.card := by omega
          let e₂ : Fin S₂.card ≃ S₂ := S₂.equivFin.symm
          let ι : Fin N₂ → Fin (N₁ + N₂ + 1) := fun i => (e₂ ⟨i.1, lt_of_lt_of_le i.2 h2⟩).1
          have hι_inj : Function.Injective ι := by
            intro i j hij
            have hsub : e₂ ⟨i.1, lt_of_lt_of_le i.2 h2⟩ = e₂ ⟨j.1, lt_of_lt_of_le j.2 h2⟩ :=
              Subtype.ext hij
            have := e₂.injective hsub
            exact Fin.ext (Fin.mk.inj this)
          have hι_nadj : ∀ i : Fin N₂, ¬ C.Adj v₀ (ι i) := fun i =>
            (Finset.mem_filter.mp (e₂ ⟨i.1, lt_of_lt_of_le i.2 h2⟩).2).2
          have hι_ne : ∀ i : Fin N₂, ι i ≠ v₀ := fun i =>
            (Finset.mem_erase.mp (Finset.mem_filter.mp (e₂ ⟨i.1, lt_of_lt_of_le i.2 h2⟩).2).1).1
          rcases hN₂ (C.comap ι) with ⟨⟨c⟩⟩ | ⟨⟨c⟩⟩
          · left
            refine top_isContained_of_inj (fun i => ι (c.toHom i))
              (hι_inj.comp c.injective) (fun i j hij => c.toHom.map_rel hij)
          · right
            let f : Fin (b + 1) → Fin (N₁ + N₂ + 1) :=
              Fin.cases v₀ (fun i => ι (c.toHom i))
            refine top_isContained_of_inj f ?_ ?_
            · intro i j
              refine Fin.cases ?_ (fun i' => ?_) i
              · refine Fin.cases (fun _ => rfl) (fun j' h => ?_) j
                exact absurd h.symm (hι_ne (c.toHom j'))
              · refine Fin.cases (fun h => ?_) (fun j' h => ?_) j
                · exact absurd h (hι_ne (c.toHom i'))
                · exact congrArg Fin.succ (c.injective (hι_inj h))
            · intro i j
              refine Fin.cases ?_ (fun i' => ?_) i
              · refine Fin.cases (fun h => absurd rfl h) (fun j' _ => ?_) j
                exact ⟨(hι_ne (c.toHom j')).symm, hι_nadj (c.toHom j')⟩
              · refine Fin.cases (fun _ => ?_) (fun j' h => ?_) j
                · exact ⟨hι_ne (c.toHom i'), fun hadj => hι_nadj (c.toHom i') hadj.symm⟩
                · have hne : i' ≠ j' := fun heq => h (congrArg Fin.succ heq)
                  have hrel := c.toHom.map_rel hne
                  exact ⟨fun heq => hne (c.injective (hι_inj heq)), hrel.2⟩

private lemma one_le_diagonalRamsey {k : ℕ} (hk : 1 ≤ k) : 1 ≤ diagonalRamsey k := by
  have hne : {N : ℕ | ∀ C : SimpleGraph (Fin N),
      (⊤ : SimpleGraph (Fin k)).IsContained C ∨
      (⊤ : SimpleGraph (Fin k)).IsContained Cᶜ}.Nonempty := by
    obtain ⟨N, hN⟩ := finite_ramsey (k + k) k k rfl
    exact ⟨N, hN⟩
  have hmem : diagonalRamsey k ∈ {N : ℕ | ∀ C : SimpleGraph (Fin N), (⊤ : SimpleGraph (Fin k)).IsContained C ∨ (⊤ : SimpleGraph (Fin k)).IsContained Cᶜ} := Nat.sInf_mem hne
  by_contra h0
  have hz : diagonalRamsey k = 0 := by omega
  rw [hz] at hmem
  rcases hmem ⊥ with ⟨⟨c⟩⟩ | ⟨⟨c⟩⟩
  · exact (c.toHom ⟨0, hk⟩).elim0
  · exact (c.toHom ⟨0, hk⟩).elim0

theorem OMA.solution : OMA.R_opg_diagonal_ramsey_numbers_R1.H1 := by
  intro hcauchy
  have hcs : CauchySeq (fun k : ℕ => Real.log (diagonalRamsey k : ℝ) / (k : ℝ)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := hcauchy m
    refine ⟨N, fun j hj k hk => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hN j k hj hk) hm
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨Real.exp c, ?_⟩
  have hexp : Tendsto (fun k : ℕ => Real.exp (Real.log (diagonalRamsey k : ℝ) / (k : ℝ)))
      atTop (𝓝 (Real.exp c)) := (Real.continuous_exp.tendsto c).comp hc
  refine hexp.congr' ?_
  refine eventually_atTop.mpr ⟨1, fun k hk => ?_⟩
  have hpos : (0 : ℝ) < (diagonalRamsey k : ℝ) := by exact_mod_cast one_le_diagonalRamsey hk
  dsimp only; rw [Real.rpow_def_of_pos hpos]
  congr 1
  ring
