import OMAStatements.S_mo_312612

open OMA.S_mo_312612

private lemma pair_cover (a b : ZMod 3) :
    ∃ c : ZMod 3, (a - c = 0 ∨ a - c = 1) ∧ (b - c = 0 ∨ b - c = 1) := by
  fin_cases a <;> fin_cases b
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩

private lemma single_cover (a : ZMod 3) :
    ∃ c : Fin 2, a - (c.val : ZMod 3) = 0 ∨ a - (c.val : ZMod 3) = 1 := by
  fin_cases a
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩

private lemma exists_cover_even (k : ℕ) :
    ∃ T : Finset (Fin (2 * k) → ZMod 3), Covers (2 * k) T ∧ T.card ≤ 3 ^ k := by
  classical
  let f : (Fin k → ZMod 3) → (Fin (2 * k) → ZMod 3) :=
    fun g i => g ⟨i.val / 2, by omega⟩
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · intro x
    have hpair : ∀ j : Fin k, ∃ c : ZMod 3,
        (x ⟨2 * j.val, by omega⟩ - c = 0 ∨ x ⟨2 * j.val, by omega⟩ - c = 1) ∧
        (x ⟨2 * j.val + 1, by omega⟩ - c = 0 ∨ x ⟨2 * j.val + 1, by omega⟩ - c = 1) :=
      fun j => pair_cover _ _
    choose g hg using hpair
    refine ⟨f g, Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩, fun i => ?_⟩
    rcases Nat.even_or_odd' i.val with ⟨q, hq | hq⟩
    · have hq_lt : q < k := by omega
      have hidx : (⟨2 * q, by omega⟩ : Fin (2 * k)) = i := Fin.ext hq.symm
      have hdiv : i.val / 2 = q := by omega
      have hfg : f g i = g ⟨q, hq_lt⟩ := by
        simp only [f]; congr 1; exact Fin.ext hdiv
      rw [hfg, ← hidx]
      exact (hg ⟨q, hq_lt⟩).1
    · have hq_lt : q < k := by omega
      have hidx : (⟨2 * q + 1, by omega⟩ : Fin (2 * k)) = i := Fin.ext hq.symm
      have hdiv : i.val / 2 = q := by omega
      have hfg : f g i = g ⟨q, hq_lt⟩ := by
        simp only [f]; congr 1; exact Fin.ext hdiv
      rw [hfg, ← hidx]
      exact (hg ⟨q, hq_lt⟩).2
  · calc (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin k → ZMod 3)).card :=
          Finset.card_image_le
      _ = 3 ^ k := by simp [ZMod.card]

private lemma exists_cover_odd (k : ℕ) :
    ∃ T : Finset (Fin (2 * k + 1) → ZMod 3), Covers (2 * k + 1) T ∧ T.card ≤ 2 * 3 ^ k := by
  classical
  let f : ((Fin k → ZMod 3) × Fin 2) → (Fin (2 * k + 1) → ZMod 3) :=
    fun p i => if h : i.val < 2 * k then p.1 ⟨i.val / 2, by omega⟩ else (p.2.val : ZMod 3)
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · intro x
    have hpair : ∀ j : Fin k, ∃ c : ZMod 3,
        (x ⟨2 * j.val, by omega⟩ - c = 0 ∨ x ⟨2 * j.val, by omega⟩ - c = 1) ∧
        (x ⟨2 * j.val + 1, by omega⟩ - c = 0 ∨ x ⟨2 * j.val + 1, by omega⟩ - c = 1) :=
      fun j => pair_cover _ _
    choose g hg using hpair
    obtain ⟨c, hc⟩ := single_cover (x ⟨2 * k, by omega⟩)
    refine ⟨f (g, c), Finset.mem_image.mpr ⟨(g, c), Finset.mem_univ _, rfl⟩, fun i => ?_⟩
    by_cases hi : i.val < 2 * k
    · rcases Nat.even_or_odd' i.val with ⟨q, hq | hq⟩
      · have hq_lt : q < k := by omega
        have hidx : (⟨2 * q, by omega⟩ : Fin (2 * k + 1)) = i := Fin.ext hq.symm
        have hdiv : i.val / 2 = q := by omega
        have hfg : f (g, c) i = g ⟨q, hq_lt⟩ := by
          simp only [f, dif_pos hi]; congr 1; exact Fin.ext hdiv
        rw [hfg, ← hidx]
        exact (hg ⟨q, hq_lt⟩).1
      · have hq_lt : q < k := by omega
        have hidx : (⟨2 * q + 1, by omega⟩ : Fin (2 * k + 1)) = i := Fin.ext hq.symm
        have hdiv : i.val / 2 = q := by omega
        have hfg : f (g, c) i = g ⟨q, hq_lt⟩ := by
          simp only [f, dif_pos hi]; congr 1; exact Fin.ext hdiv
        rw [hfg, ← hidx]
        exact (hg ⟨q, hq_lt⟩).2
    · have hi_eq : i = ⟨2 * k, by omega⟩ := Fin.ext (show i.val = 2 * k by omega)
      have hfg : f (g, c) i = (c.val : ZMod 3) := by simp only [f, dif_neg hi]
      rw [hfg, hi_eq]
      exact hc
  · calc (Finset.univ.image f).card ≤ (Finset.univ : Finset ((Fin k → ZMod 3) × Fin 2)).card :=
          Finset.card_image_le
      _ = 2 * 3 ^ k := by simp [ZMod.card, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_312612.main := by
  intro n hn
  rw [Finset.mem_Icc] at hn
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨T, hcov, hcard⟩ := exists_cover_even k
    refine ⟨T, hcov, ?_⟩
    have hcardR : (T.card : ℝ) ≤ (3 : ℝ) ^ k := by exact_mod_cast hcard
    refine le_trans hcardR ?_
    have hk1 : 1 ≤ k := by omega
    have hk10 : k ≤ 10 := by omega
    interval_cases k <;> norm_num
  · obtain ⟨T, hcov, hcard⟩ := exists_cover_odd k
    refine ⟨T, hcov, ?_⟩
    have hcardR : (T.card : ℝ) ≤ 2 * (3 : ℝ) ^ k := by exact_mod_cast hcard
    refine le_trans hcardR ?_
    have hk1 : 1 ≤ k := by omega
    have hk9 : k ≤ 9 := by omega
    interval_cases k <;> norm_num
