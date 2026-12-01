import OMAReductions.R_Erdos70_erdos_70_variants_omega_times_two_four_R2

open Cardinal Ordinal

private lemma triplewise_of_lt {P : ℝ → ℝ → ℝ → Prop}
    (hsym : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      (P x y z ↔ P y x z) ∧ (P x y z ↔ P x z y))
    {s : Set ℝ}
    (hord : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x < y → y < z → P x y z) :
    s.Triplewise P := by
  intro x hx y hy z hz hxy hyz hxz
  have h12 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c → P b a c :=
    fun a b c h1 h2 h3 => (hsym a b c h1 h2 h3).1.mp
  have h23 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c → P a c b :=
    fun a b c h1 h2 h3 => (hsym a b c h1 h2 h3).2.mp
  rcases lt_or_gt_of_ne hxy with hxy' | hxy' <;>
  rcases lt_or_gt_of_ne hyz with hyz' | hyz' <;>
  rcases lt_or_gt_of_ne hxz with hxz' | hxz'
  · exact hord x hx y hy z hz hxy' hyz'
  · linarith
  · exact h23 x z y hxz hyz.symm hxy (hord x hx z hz y hy hxz' hyz')
  · exact h23 x z y hxz hyz.symm hxy
      (h12 z x y hxz.symm hxy hyz.symm (hord z hz x hx y hy hxz' hxy'))
  · exact h12 y x z hxy.symm hxz hyz (hord y hy x hx z hz hxy' hxz')
  · exact h12 y x z hxy.symm hxz hyz
      (h23 y z x hyz hxz.symm hxy.symm (hord y hy z hz x hx hyz' hxz'))
  · linarith
  · exact h12 y x z hxy.symm hxz hyz
      (h23 y z x hyz hxz.symm hxy.symm
        (h12 z y x hyz.symm hxy.symm hxz.symm (hord z hz y hy x hx hyz' hxy')))

theorem OMA.solution : OMA.R_Erdos70_erdos_70_variants_omega_times_two_four_R2.H1 := by
  intro h2 isRed hsym
  rcases h2 isRed hsym with
    ⟨a, b, ha, hb, hab, haaa, haab, habb, hbbb⟩ |
    ⟨x₁, x₂, x₃, x₄, h12, h23, h34, hb1, hb2, hb3, hb4⟩
  · left
    have htype : Ordinal.type ((· < ·) : (ω * 2).ToType → (ω * 2).ToType → Prop) =
        Ordinal.type (Sum.Lex ((· < ·) : ℕ → ℕ → Prop) ((· < ·) : ℕ → ℕ → Prop)) := by
      rw [Ordinal.type_toType, Ordinal.type_sum_lex, Ordinal.type_nat_lt, Ordinal.mul_two]
    have hrel : ((· < ·) : (ω * 2).ToType → (ω * 2).ToType → Prop) ≃r
        Sum.Lex ((· < ·) : ℕ → ℕ → Prop) ((· < ·) : ℕ → ℕ → Prop) :=
      Classical.choice (Ordinal.type_eq.mp htype)
    let hiso : (ω * 2).ToType ≃o ℕ ⊕ₗ ℕ :=
      OrderIso.ofRelIsoLT
        { toEquiv := hrel.toEquiv.trans toLex
          map_rel_iff' := by
            intro x y
            exact hrel.map_rel_iff }
    let f : ℕ ⊕ₗ ℕ → ℝ := fun s =>
      match ofLex s with
      | Sum.inl i => a i
      | Sum.inr j => b j
    have hf : StrictMono f := by
      intro p q hpq
      cases hp : ofLex p with
      | inl i =>
        cases hq : ofLex q with
        | inl j =>
          have hij : i < j := by
            have : Sum.Lex (· < ·) (· < ·) (ofLex p) (ofLex q) := hpq
            rw [hp, hq] at this
            simpa using this
          simpa [f, hp, hq] using ha hij
        | inr j =>
          simpa [f, hp, hq] using hab i j
      | inr i =>
        cases hq : ofLex q with
        | inl j =>
          have : Sum.Lex (· < ·) (· < ·) (ofLex p) (ofLex q) := hpq
          rw [hp, hq] at this
          cases this
        | inr j =>
          have hij : i < j := by
            have : Sum.Lex (· < ·) (· < ·) (ofLex p) (ofLex q) := hpq
            rw [hp, hq] at this
            simpa using this
          simpa [f, hp, hq] using hb hij
    let g : (ℕ ⊕ₗ ℕ) ↪o ℝ := OrderEmbedding.ofStrictMono f hf
    refine ⟨hiso.toOrderEmbedding.trans g, ?_⟩
    refine triplewise_of_lt hsym ?_
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ _ ⟨r, rfl⟩ hpq hqr
    set p' := hiso p
    set q' := hiso q
    set r' := hiso r
    have hpq' : p' < q' := by
      have : f p' < f q' := hpq
      exact hf.lt_iff_lt.mp this
    have hqr' : q' < r' := by
      have : f q' < f r' := hqr
      exact hf.lt_iff_lt.mp this
    change isRed (f p') (f q') (f r')
    cases hp : ofLex p' with
    | inl i =>
      cases hq : ofLex q' with
      | inl j =>
        have hij : i < j := by
          have : Sum.Lex (· < ·) (· < ·) (ofLex p') (ofLex q') := hpq'
          rw [hp, hq] at this
          simpa using this
        cases hr : ofLex r' with
        | inl k =>
          have hjk : j < k := by
            have : Sum.Lex (· < ·) (· < ·) (ofLex q') (ofLex r') := hqr'
            rw [hq, hr] at this
            simpa using this
          simpa [f, hp, hq, hr] using haaa i j k hij hjk
        | inr k =>
          simpa [f, hp, hq, hr] using haab i j k hij
      | inr j =>
        cases hr : ofLex r' with
        | inl k =>
          have : Sum.Lex (· < ·) (· < ·) (ofLex q') (ofLex r') := hqr'
          rw [hq, hr] at this
          cases this
        | inr k =>
          have hjk : j < k := by
            have : Sum.Lex (· < ·) (· < ·) (ofLex q') (ofLex r') := hqr'
            rw [hq, hr] at this
            simpa using this
          simpa [f, hp, hq, hr] using habb i j k hjk
    | inr i =>
      cases hq : ofLex q' with
      | inl j =>
        have : Sum.Lex (· < ·) (· < ·) (ofLex p') (ofLex q') := hpq'
        rw [hp, hq] at this
        cases this
      | inr j =>
        have hij : i < j := by
          have : Sum.Lex (· < ·) (· < ·) (ofLex p') (ofLex q') := hpq'
          rw [hp, hq] at this
          simpa using this
        cases hr : ofLex r' with
        | inl k =>
          have : Sum.Lex (· < ·) (· < ·) (ofLex q') (ofLex r') := hqr'
          rw [hq, hr] at this
          cases this
        | inr k =>
          have hjk : j < k := by
            have : Sum.Lex (· < ·) (· < ·) (ofLex q') (ofLex r') := hqr'
            rw [hq, hr] at this
            simpa using this
          simpa [f, hp, hq, hr] using hbbb i j k hij hjk
  · right
    let F : Finset ℝ := {x₁, x₂, x₃, x₄}
    refine ⟨(F : Set ℝ), ?_, ?_⟩
    · have hcard : F.card = 4 := by
        have h13 : x₁ < x₃ := lt_trans h12 h23
        have h14 : x₁ < x₄ := lt_trans h13 h34
        have h24 : x₂ < x₄ := lt_trans h23 h34
        simp [F, Finset.card_insert_of_notMem, ne_of_lt h12, ne_of_lt h13, ne_of_lt h14,
          ne_of_lt h23, ne_of_lt h24, ne_of_lt h34]
      change #F = 4
      rw [Cardinal.mk_fintype, Fintype.card_coe, hcard]
      norm_num
    · have hnsym : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
          (¬ isRed x y z ↔ ¬ isRed y x z) ∧ (¬ isRed x y z ↔ ¬ isRed x z y) := by
        intro x y z h1 h2 h3
        exact ⟨not_congr (hsym x y z h1 h2 h3).1, not_congr (hsym x y z h1 h2 h3).2⟩
      refine triplewise_of_lt hnsym ?_
      intro u hu v hv w hw huv hvw
      simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv hw
      rcases hu with rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl | rfl <;>
      first | linarith | exact hb1 | exact hb2 | exact hb3 | exact hb4
