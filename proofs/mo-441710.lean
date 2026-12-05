import OMAStatements.S_mo_441710

namespace OMA_mo_441710

open OMA.S_mo_441710

structure Pfx where
  len : ℕ
  val : Fin len → ℕ

noncomputable def step (C : ℕ → Set (ℕ → ℕ)) (hC : ∀ i, FinitelyMeetable (C i))
    (k : ℕ) (p : Pfx) (b : Bool) : Pfx :=
  let r : Fin (p.len + 1) → ℕ := Fin.snoc p.val (if b then 1 else 0)
  let hex := hC k (p.len + 1) r
  ⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex).2⟩

lemma step_len (C : ℕ → Set (ℕ → ℕ)) (hC : ∀ i, FinitelyMeetable (C i))
    (k : ℕ) (p : Pfx) (b : Bool) :
    p.len + 1 ≤ (step C hC k p b).len := by
  classical
  dsimp only [step]
  exact (Classical.choose_spec (hC k (p.len + 1) (Fin.snoc p.val (if b then 1 else 0)))).1

lemma step_spec (C : ℕ → Set (ℕ → ℕ)) (hC : ∀ i, FinitelyMeetable (C i))
    (k : ℕ) (p : Pfx) (b : Bool) :
    let q := step C hC k p b
    p.len + 1 ≤ q.len ∧
    (∀ i : Fin p.len, q.val (Fin.castLE (Nat.le_of_succ_le (step_len C hC k p b)) i) = p.val i) ∧
    q.val ⟨p.len, Nat.lt_of_lt_of_le (Nat.lt_succ_self p.len) (step_len C hC k p b)⟩ =
      (if b then 1 else 0) ∧
    (∀ f : ℕ → ℕ, (∀ j : Fin q.len, f j = q.val j) → f ∈ C k) := by
  classical
  dsimp only [step]
  set r : Fin (p.len + 1) → ℕ := Fin.snoc p.val (if b then 1 else 0)
  set hex := hC k (p.len + 1) r
  have hm : p.len + 1 ≤ Classical.choose hex := (Classical.choose_spec hex).1
  obtain ⟨hs_ext, hs_in⟩ := Classical.choose_spec (Classical.choose_spec hex).2
  refine ⟨hm, ?_, ?_, hs_in⟩
  · intro i
    exact (congrArg (Classical.choose (Classical.choose_spec hex).2) (Fin.ext rfl)).trans
      ((hs_ext (Fin.castSucc i)).trans (by simp [r, Fin.snoc_castSucc]))
  · exact (congrArg (Classical.choose (Classical.choose_spec hex).2) (Fin.ext rfl)).trans
      ((hs_ext (Fin.last p.len)).trans (by simp [r, Fin.snoc_last]))

noncomputable def chain (C : ℕ → Set (ℕ → ℕ)) (hC : ∀ i, FinitelyMeetable (C i))
    (σ : ℕ → Bool) : ℕ → Pfx
  | 0 => ⟨0, Fin.elim0⟩
  | k + 1 => step C hC k (chain C hC σ k) (σ k)

lemma chain_len_ge (C : ℕ → Set (ℕ → ℕ)) (hC : ∀ i, FinitelyMeetable (C i))
    (σ : ℕ → Bool) : ∀ k : ℕ, k ≤ (chain C hC σ k).len
  | 0 => le_rfl
  | k + 1 => by
    have ih := chain_len_ge C hC σ k
    have hs := (step_spec C hC k (chain C hC σ k) (σ k)).1
    change (chain C hC σ k).len + 1 ≤ (chain C hC σ (k + 1)).len at hs
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (by omega))

lemma chain_mono_val (C : ℕ → Set (ℕ → ℕ)) (hC : ∀ i, FinitelyMeetable (C i))
    (σ : ℕ → Bool) (k d : ℕ) (x : ℕ) (hx : x < (chain C hC σ k).len) :
    ∃ hxd : x < (chain C hC σ (k + d)).len,
      (chain C hC σ (k + d)).val ⟨x, hxd⟩ = (chain C hC σ k).val ⟨x, hx⟩ := by
  induction d with
  | zero => exact ⟨hx, rfl⟩
  | succ d ih =>
    obtain ⟨hxd, hval⟩ := ih
    have hs := step_spec C hC (k + d) (chain C hC σ (k + d)) (σ (k + d))
    have hs1 : (chain C hC σ (k + d)).len + 1 ≤ (chain C hC σ (k + (d + 1))).len := hs.1
    have hxd1 : x < (chain C hC σ (k + (d + 1))).len := Nat.lt_of_lt_of_le hxd (Nat.le_of_succ_le hs1)
    refine ⟨hxd1, ?_⟩
    have hstep := hs.2.1 ⟨x, hxd⟩
    simpa [chain, hval] using hstep

noncomputable def embFun (C : ℕ → Set (ℕ → ℕ)) (hC : ∀ i, FinitelyMeetable (C i))
    (σ : ℕ → Bool) (x : ℕ) : ℕ :=
  (chain C hC σ (x + 1)).val ⟨x, by have := chain_len_ge C hC σ (x + 1); omega⟩

lemma embFun_eq_chain (C : ℕ → Set (ℕ → ℕ)) (hC : ∀ i, FinitelyMeetable (C i))
    (σ : ℕ → Bool) (k x : ℕ) (hx : x < (chain C hC σ k).len) :
    embFun C hC σ x = (chain C hC σ k).val ⟨x, hx⟩ := by
  dsimp [embFun]
  rcases le_or_gt k (x + 1) with hle | hgt
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hm := (chain_mono_val C hC σ k d x hx).2
    have hx' : x < (chain C hC σ (x + 1)).len := by
      have := chain_len_ge C hC σ (x + 1)
      omega
    have hcongr : ∀ {a b : ℕ} (h : a = b) (ha : x < (chain C hC σ a).len) (hb : x < (chain C hC σ b).len),
        (chain C hC σ a).val ⟨x, ha⟩ = (chain C hC σ b).val ⟨x, hb⟩ := by
      rintro a _ rfl ha hb
      rfl
    exact (hcongr hd hx' _).trans hm
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hgt.le
    have hx1 : x < (chain C hC σ (x + 1)).len := by
      have := chain_len_ge C hC σ (x + 1)
      omega
    have hm := (chain_mono_val C hC σ (x + 1) d x hx1).2
    subst hd
    simpa using hm.symm

lemma embFun_mem (C : ℕ → Set (ℕ → ℕ)) (hC : ∀ i, FinitelyMeetable (C i))
    (σ : ℕ → Bool) (k : ℕ) : embFun C hC σ ∈ C k := by
  have hs := (step_spec C hC k (chain C hC σ k) (σ k)).2.2.2
  refine hs (embFun C hC σ) fun j => ?_
  exact embFun_eq_chain C hC σ (k + 1) j.val j.isLt

lemma chain_eq_of_prefix_eq (C : ℕ → Set (ℕ → ℕ)) (hC : ∀ i, FinitelyMeetable (C i))
    (σ₁ σ₂ : ℕ → Bool) (k : ℕ) (h : ∀ j < k, σ₁ j = σ₂ j) :
    chain C hC σ₁ k = chain C hC σ₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    have hk := h k (Nat.lt_succ_self k)
    simp only [chain, ih', hk]

lemma embFun_inj (C : ℕ → Set (ℕ → ℕ)) (hC : ∀ i, FinitelyMeetable (C i)) :
    Function.Injective (embFun C hC) := by
  classical
  intro σ₁ σ₂ heq
  by_contra hne
  have hex : ∃ k : ℕ, σ₁ k ≠ σ₂ k := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  let k₀ := Nat.find hex
  have hk₀_ne : σ₁ k₀ ≠ σ₂ k₀ := Nat.find_spec hex
  have hpre : ∀ j < k₀, σ₁ j = σ₂ j := fun j hj => by
    by_contra hne_j
    exact Nat.find_min hex hj hne_j
  have hch := chain_eq_of_prefix_eq C hC σ₁ σ₂ k₀ hpre
  set x : ℕ := (chain C hC σ₁ k₀).len
  have hs₁ := step_spec C hC k₀ (chain C hC σ₁ k₀) (σ₁ k₀)
  have hs₂ := step_spec C hC k₀ (chain C hC σ₁ k₀) (σ₂ k₀)
  have hx₁ : x < (chain C hC σ₁ (k₀ + 1)).len := by
    have hst : x + 1 ≤ (chain C hC σ₁ (k₀ + 1)).len := hs₁.1
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self x) hst
  have hx₂ : x < (chain C hC σ₂ (k₀ + 1)).len := by
    have hst : (chain C hC σ₂ k₀).len + 1 ≤ (chain C hC σ₂ (k₀ + 1)).len :=
      step_len C hC k₀ (chain C hC σ₂ k₀) (σ₂ k₀)
    rw [← hch] at hst
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self x) hst
  have hv₁ : embFun C hC σ₁ x = if σ₁ k₀ then 1 else 0 := by
    rw [embFun_eq_chain C hC σ₁ (k₀ + 1) x hx₁]
    exact hs₁.2.2.1
  have hv₂ : embFun C hC σ₂ x = if σ₂ k₀ then 1 else 0 := by
    rw [embFun_eq_chain C hC σ₂ (k₀ + 1) x hx₂]
    have hcongr : ∀ {a b : Pfx} (h : a = b) (ha : x < a.len) (hb : x < b.len),
        a.val ⟨x, ha⟩ = b.val ⟨x, hb⟩ := by
      rintro a _ rfl _ _; rfl
    have hst : chain C hC σ₂ (k₀ + 1) = step C hC k₀ (chain C hC σ₁ k₀) (σ₂ k₀) := by
      simp only [chain, hch]
    rw [hcongr hst hx₂ (Nat.lt_of_lt_of_le (Nat.lt_succ_self x) hs₂.1)]
    exact hs₂.2.2.1
  have hfx := congrFun heq x
  rw [hv₁, hv₂] at hfx
  cases h1 : σ₁ k₀ <;> cases h2 : σ₂ k₀ <;> simp_all

end OMA_mo_441710

theorem OMA.solution : type_of% @OMA.S_mo_441710.main := by
  intro C hC
  refine ⟨⟨OMA_mo_441710.embFun C hC (fun _ => false), ?_⟩, ?_⟩
  · rw [Set.mem_iInter]
    intro k
    exact OMA_mo_441710.embFun_mem C hC _ k
  · let Φ : (ℕ → Bool) → {f : ℕ → ℕ // ∀ i, f ∈ C i} :=
      fun σ => ⟨OMA_mo_441710.embFun C hC σ, OMA_mo_441710.embFun_mem C hC σ⟩
    have hΦ_inj : Function.Injective Φ := fun σ₁ σ₂ h =>
      OMA_mo_441710.embFun_inj C hC (congrArg Subtype.val h)
    have hle₁ : Cardinal.mk (ℕ → Bool) ≤ Cardinal.mk {f : ℕ → ℕ // ∀ i, f ∈ C i} :=
      Cardinal.mk_le_of_injective hΦ_inj
    have hle₂ : Cardinal.mk {f : ℕ → ℕ // ∀ i, f ∈ C i} ≤ Cardinal.mk (ℕ → ℕ) :=
      Cardinal.mk_subtype_le _
    have hbool : Cardinal.mk (ℕ → Bool) = (2 : Cardinal) ^ Cardinal.aleph0 := by
      simp [Cardinal.mk_pi]
    have hnat : Cardinal.mk (ℕ → ℕ) = Cardinal.aleph0 ^ Cardinal.aleph0 := by
      simp [Cardinal.mk_pi]
    have heq_card : (2 : Cardinal) ^ Cardinal.aleph0 = Cardinal.aleph0 ^ Cardinal.aleph0 := by
      apply le_antisymm
      · exact Cardinal.power_le_power_right (by norm_num)
      · have h1 : Cardinal.aleph0 ≤ (2 : Cardinal) ^ Cardinal.aleph0 :=
          Cardinal.aleph0_lt_continuum.le
        calc Cardinal.aleph0 ^ Cardinal.aleph0
            ≤ ((2 : Cardinal) ^ Cardinal.aleph0) ^ Cardinal.aleph0 :=
              Cardinal.power_le_power_right h1
          _ = (2 : Cardinal) ^ (Cardinal.aleph0 * Cardinal.aleph0) := by
              rw [← Cardinal.power_mul]
          _ = (2 : Cardinal) ^ Cardinal.aleph0 := by
              rw [Cardinal.aleph0_mul_aleph0]
    rw [hbool, heq_card, ← hnat] at hle₁
    exact le_antisymm hle₂ hle₁
