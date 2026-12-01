import OMAStatements.S_oeis_a284873

open OMA.S_oeis_a284873

namespace OMA_oeis_a284873

private lemma reflectedIndex_invol {n : ℕ} (c i : Fin n) :
    reflectedIndex c (reflectedIndex c i) = i := by
  apply Fin.ext
  change (c.val + n - (c.val + n - i.val) % n) % n = i.val
  have hc := c.isLt
  have hi := i.isLt
  by_cases h : i.val ≤ c.val
  · have h1 : (c.val + n - i.val) % n = c.val - i.val := by
      have : c.val + n - i.val = (c.val - i.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have : c.val + n - (c.val - i.val) = i.val + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have h1 : (c.val + n - i.val) % n = c.val + n - i.val := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have : c.val + n - (c.val + n - i.val) = i.val := by omega
    rw [this, Nat.mod_eq_of_lt hi]

private lemma reflectedIndex_comp {n : ℕ} (c d i : Fin n) :
    (reflectedIndex c (reflectedIndex d i)).val = (i.val + c.val + n - d.val) % n := by
  change (c.val + n - (d.val + n - i.val) % n) % n = (i.val + c.val + n - d.val) % n
  have hc := c.isLt
  have hd := d.isLt
  have hi := i.isLt
  by_cases h : i.val ≤ d.val
  · have h1 : (d.val + n - i.val) % n = d.val - i.val := by
      have : d.val + n - i.val = (d.val - i.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : c.val + n - (d.val - i.val) = i.val + c.val + n - d.val := by omega
    rw [h2]
  · have h1 : (d.val + n - i.val) % n = d.val + n - i.val := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : i.val + c.val + n - d.val = (c.val + n - (d.val + n - i.val)) + n := by omega
    rw [h2, Nat.add_mod_right]

private def Fix (n k : ℕ) (c : Fin n) : Finset (Fin n → Fin k) :=
  (Finset.univ : Finset (Fin n → Fin k)).filter fun w => ∀ i, w i = w (reflectedIndex c i)

private def orb (n : ℕ) (c : Fin n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter fun i => i.val ≤ (reflectedIndex c i).val

private lemma card_fun_sub {n k : ℕ} (s : Finset (Fin n)) :
    (Finset.univ : Finset ({i : Fin n // i ∈ s} → Fin k)).card = k ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, pow_zero]
    have huniq : (Finset.univ : Finset ({i : Fin n // i ∈ (∅ : Finset (Fin n))} → Fin k)) =
        {fun x => False.elim (Finset.notMem_empty x.1 x.2)} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext x
      exact False.elim (Finset.notMem_empty x.1 x.2)
    rw [huniq, Finset.card_singleton]
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, pow_succ', ← ih]
    have hbij : (Finset.univ : Finset ({i : Fin n // i ∈ insert a s} → Fin k)).card =
        ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset ({i : Fin n // i ∈ s} → Fin k))).card := by
      refine Finset.card_bij
        (fun f _ => (f ⟨a, Finset.mem_insert_self a s⟩, fun x => f ⟨x.1, Finset.mem_insert_of_mem x.2⟩))
        ?_ ?_ ?_
      · intro _ _; exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
      · intro f₁ _ f₂ _ heq
        have h1 : f₁ ⟨a, Finset.mem_insert_self a s⟩ = f₂ ⟨a, Finset.mem_insert_self a s⟩ :=
          congrArg Prod.fst heq
        have h2 : (fun x : {i : Fin n // i ∈ s} => f₁ ⟨x.1, Finset.mem_insert_of_mem x.2⟩) =
            fun x => f₂ ⟨x.1, Finset.mem_insert_of_mem x.2⟩ := congrArg Prod.snd heq
        funext ⟨i, hi⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact h1
        · exact congrFun h2 ⟨i, his⟩
      · intro ⟨v, g⟩ _
        let f : {i : Fin n // i ∈ insert a s} → Fin k := fun x =>
          if h : x.1 = a then v else g ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
        refine ⟨f, Finset.mem_univ _, ?_⟩
        apply Prod.ext
        · simp [f]
        · funext ⟨i, hi⟩
          have hne : i ≠ a := fun h => ha (h ▸ hi)
          simp [f, hne]
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]

private lemma card_Fix (n k : ℕ) (c : Fin n) : (Fix n k c).card = k ^ (orb n c).card := by
  classical
  have hbij : (Fix n k c).card =
      (Finset.univ : Finset ({i : Fin n // i ∈ orb n c} → Fin k)).card := by
    refine Finset.card_bij (fun w _ => fun x => w x.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro w₁ hw₁ w₂ hw₂ heq
      simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      funext i
      by_cases hle : i.val ≤ (reflectedIndex c i).val
      · have hi : i ∈ orb n c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
        exact congrFun heq ⟨i, hi⟩
      · have hle' : (reflectedIndex c i).val ≤ (reflectedIndex c (reflectedIndex c i)).val := by
          rw [reflectedIndex_invol]; omega
        have hi' : reflectedIndex c i ∈ orb n c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle'⟩
        rw [hw₁ i, hw₂ i]
        exact congrFun heq ⟨reflectedIndex c i, hi'⟩
    · intro f _
      let w : Fin n → Fin k := fun i =>
        if hle : i.val ≤ (reflectedIndex c i).val then
          f ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩
        else
          f ⟨reflectedIndex c i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [reflectedIndex_invol]; omega⟩⟩
      have hw : w ∈ Fix n k c := by
        simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        dsimp only [w]
        by_cases h1 : i.val ≤ (reflectedIndex c i).val
        · rw [dif_pos h1]
          by_cases h2 : (reflectedIndex c i).val ≤ (reflectedIndex c (reflectedIndex c i)).val
          · rw [dif_pos h2]
            have heqi : i = reflectedIndex c i := by
              rw [reflectedIndex_invol] at h2
              exact Fin.ext (by omega)
            congr 1
            exact Subtype.ext heqi
          · rw [dif_neg h2]
            congr 1
            exact Subtype.ext (reflectedIndex_invol c i).symm
        · rw [dif_neg h1]
          have h2 : (reflectedIndex c i).val ≤ (reflectedIndex c (reflectedIndex c i)).val := by
            rw [reflectedIndex_invol]; omega
          rw [dif_pos h2]
      refine ⟨w, hw, ?_⟩
      funext ⟨i, hi⟩
      simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [w, dif_pos hi]
  rw [hbij, card_fun_sub]

private lemma two_mul_card_orb (n : ℕ) (c : Fin n) :
    2 * (orb n c).card = n + ((Finset.univ : Finset (Fin n)).filter fun i => reflectedIndex c i = i).card := by
  let A : Finset (Fin n) := Finset.univ.filter fun i => i.val < (reflectedIndex c i).val
  let B : Finset (Fin n) := Finset.univ.filter fun i => (reflectedIndex c i).val < i.val
  let FP : Finset (Fin n) := Finset.univ.filter fun i => reflectedIndex c i = i
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun i _ => reflectedIndex c i) ?_ ?_ ?_
    · intro i hi
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [reflectedIndex_invol]; exact hi
    · intro i₁ _ i₂ _ heq
      have := congrArg (reflectedIndex c) heq
      rwa [reflectedIndex_invol, reflectedIndex_invol] at this
    · intro j hj
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨reflectedIndex c j, ?_, reflectedIndex_invol c j⟩
      rw [reflectedIndex_invol]; exact hj
  have horb_eq : orb n c = A ∪ FP := by
    ext i
    simp only [orb, A, FP, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hle
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (Fin.ext heq.symm)
    · rintro (hlt | heq)
      · exact Nat.le_of_lt hlt
      · rw [heq]
  have hdisjAF : Disjoint A FP := by
    rw [Finset.disjoint_left]
    intro i hA hF
    simp only [A, FP, Finset.mem_filter, Finset.mem_univ, true_and] at hA hF
    rw [hF] at hA; exact Nat.lt_irrefl _ hA
  have hdisjAB : Disjoint (A ∪ FP) B := by
    rw [Finset.disjoint_left]
    intro i hAF hB
    simp only [A, B, FP, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hAF hB
    rcases hAF with hA | hF
    · omega
    · rw [hF] at hB; exact Nat.lt_irrefl _ hB
  have huniv : (A ∪ FP) ∪ B = Finset.univ := by
    ext i
    simp only [A, B, FP, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases Nat.lt_trichotomy i.val (reflectedIndex c i).val with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (Fin.ext h2.symm))
    · exact Or.inr h3
  have htot : (A ∪ FP).card + B.card = n := by
    rw [← Finset.card_union_of_disjoint hdisjAB, huniv, Finset.card_univ, Fintype.card_fin]
  rw [horb_eq]
  rw [Finset.card_union_of_disjoint hdisjAF] at htot ⊢
  change 2 * (A.card + FP.card) = n + FP.card
  omega

private lemma card_fp_odd {n : ℕ} (hodd : Odd n) (c : Fin n) :
    ((Finset.univ : Finset (Fin n)).filter fun i => reflectedIndex c i = i).card = 1 := by
  rcases hodd with ⟨m, rfl⟩
  let i₀ : Fin (2 * m + 1) :=
    if c.val % 2 = 0 then ⟨c.val / 2, by omega⟩ else ⟨(c.val + 2 * m + 1) / 2, by omega⟩
  have huniq : ∀ i : Fin (2 * m + 1), reflectedIndex c i = i ↔ i = i₀ := by
    intro i
    have hc := c.isLt
    have hi := i.isLt
    constructor
    · intro hfix
      have hv : (c.val + (2 * m + 1) - i.val) % (2 * m + 1) = i.val := congrArg Fin.val hfix
      have hval : c.val - i.val = i.val ∨ c.val + (2 * m + 1) - i.val = i.val := by
        by_cases hle : i.val ≤ c.val
        · left
          have h1 : (c.val + (2 * m + 1) - i.val) % (2 * m + 1) = c.val - i.val := by
            have : c.val + (2 * m + 1) - i.val = (c.val - i.val) + (2 * m + 1) := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · right
          have h1 : (c.val + (2 * m + 1) - i.val) % (2 * m + 1) = c.val + (2 * m + 1) - i.val :=
            Nat.mod_eq_of_lt (by omega)
          omega
      apply Fin.ext
      dsimp only [i₀]
      split_ifs with hev
      · change i.val = c.val / 2; omega
      · change i.val = (c.val + 2 * m + 1) / 2; omega
    · rintro rfl
      apply Fin.ext
      change (c.val + (2 * m + 1) - i₀.val) % (2 * m + 1) = i₀.val
      dsimp only [i₀]
      split_ifs with hev
      · have : c.val + (2 * m + 1) - c.val / 2 = c.val / 2 + (2 * m + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have : c.val + (2 * m + 1) - (c.val + 2 * m + 1) / 2 = (c.val + 2 * m + 1) / 2 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
  have hset : (Finset.univ.filter fun i : Fin (2 * m + 1) => reflectedIndex c i = i) = {i₀} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, huniq]
  rw [hset, Finset.card_singleton]

private lemma card_fp_even_even {h : ℕ} (hh : 0 < h) (c : Fin (2 * h)) (hc : c.val % 2 = 0) :
    ((Finset.univ : Finset (Fin (2 * h))).filter fun i => reflectedIndex c i = i).card = 2 := by
  let i₁ : Fin (2 * h) := ⟨c.val / 2, by omega⟩
  let i₂ : Fin (2 * h) := ⟨c.val / 2 + h, by omega⟩
  have hne : i₁ ≠ i₂ := by
    intro heq
    have := congrArg Fin.val heq
    dsimp only [i₁, i₂] at this
    omega
  have hset : (Finset.univ.filter fun i : Fin (2 * h) => reflectedIndex c i = i) = {i₁, i₂} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    have hclt := c.isLt
    have hilt := i.isLt
    constructor
    · intro hfix
      have hv : (c.val + 2 * h - i.val) % (2 * h) = i.val := congrArg Fin.val hfix
      by_cases hle : i.val ≤ c.val
      · left; apply Fin.ext; dsimp only [i₁]
        have h1 : (c.val + 2 * h - i.val) % (2 * h) = c.val - i.val := by
          have : c.val + 2 * h - i.val = (c.val - i.val) + 2 * h := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · right; apply Fin.ext; dsimp only [i₂]
        have h1 : (c.val + 2 * h - i.val) % (2 * h) = c.val + 2 * h - i.val :=
          Nat.mod_eq_of_lt (by omega)
        omega
    · rintro (rfl | rfl)
      · apply Fin.ext
        change (c.val + 2 * h - c.val / 2) % (2 * h) = c.val / 2
        have : c.val + 2 * h - c.val / 2 = c.val / 2 + 2 * h := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · apply Fin.ext
        change (c.val + 2 * h - (c.val / 2 + h)) % (2 * h) = c.val / 2 + h
        have : c.val + 2 * h - (c.val / 2 + h) = c.val / 2 + h := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
  rw [hset, Finset.card_pair hne]

private lemma card_fp_even_odd {h : ℕ} (c : Fin (2 * h)) (hc : c.val % 2 = 1) :
    ((Finset.univ : Finset (Fin (2 * h))).filter fun i => reflectedIndex c i = i).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hfix
  have hv : (c.val + 2 * h - i.val) % (2 * h) = i.val := congrArg Fin.val hfix
  have hclt := c.isLt
  have hilt := i.isLt
  by_cases hle : i.val ≤ c.val
  · have h1 : (c.val + 2 * h - i.val) % (2 * h) = c.val - i.val := by
      have : c.val + 2 * h - i.val = (c.val - i.val) + 2 * h := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h1 : (c.val + 2 * h - i.val) % (2 * h) = c.val + 2 * h - i.val :=
      Nat.mod_eq_of_lt (by omega)
    omega

private lemma card_Fix_odd {n k : ℕ} (hodd : Odd n) (c : Fin n) :
    (Fix n k c).card = k ^ ((n + 1) / 2) := by
  rw [card_Fix]
  have h2 := two_mul_card_orb n c
  rw [card_fp_odd hodd c] at h2
  have : (orb n c).card = (n + 1) / 2 := by omega
  rw [this]

private lemma card_Fix_even_even {h k : ℕ} (hh : 0 < h) (c : Fin (2 * h)) (hc : c.val % 2 = 0) :
    (Fix (2 * h) k c).card = k ^ (h + 1) := by
  rw [card_Fix]
  have h2 := two_mul_card_orb (2 * h) c
  rw [card_fp_even_even hh c hc] at h2
  have : (orb (2 * h) c).card = h + 1 := by omega
  rw [this]

private lemma card_Fix_even_odd {h k : ℕ} (c : Fin (2 * h)) (hc : c.val % 2 = 1) :
    (Fix (2 * h) k c).card = k ^ h := by
  rw [card_Fix]
  have h2 := two_mul_card_orb (2 * h) c
  rw [card_fp_even_odd c hc] at h2
  have : (orb (2 * h) c).card = h := by omega
  rw [this]

private lemma sum_card_Fix_even {h k : ℕ} (hh : 0 < h) :
    ∑ c : Fin (2 * h), (Fix (2 * h) k c).card = h * (k + 1) * k ^ h := by
  let E : Finset (Fin (2 * h)) := Finset.univ.filter fun c => c.val % 2 = 0
  let O : Finset (Fin (2 * h)) := Finset.univ.filter fun c => c.val % 2 = 1
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hun : E ∪ O = Finset.univ := by
    ext c
    simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hEcard : E.card = h := by
    have : E.card = (Finset.univ : Finset (Fin h)).card := by
      refine Finset.card_bij (fun c _ => ⟨c.val / 2, by omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro c₁ h1 c₂ h2 heq
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hv : c₁.val / 2 = c₂.val / 2 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro j _
        exact ⟨⟨2 * j.val, by omega⟩, by simp [E], Fin.ext (by change (2 * j.val) / 2 = j.val; omega)⟩
    rw [this, Finset.card_univ, Fintype.card_fin]
  have hOcard : O.card = h := by
    have htot : E.card + O.card = 2 * h := by
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
    omega
  rw [← hun, Finset.sum_union hdisj]
  have hsumE : ∑ c ∈ E, (Fix (2 * h) k c).card = h * k ^ (h + 1) := by
    have : ∀ c ∈ E, (Fix (2 * h) k c).card = k ^ (h + 1) := by
      intro c hc
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact card_Fix_even_even hh c hc
    rw [Finset.sum_congr rfl this, Finset.sum_const, hEcard]
    rfl
  have hsumO : ∑ c ∈ O, (Fix (2 * h) k c).card = h * k ^ h := by
    have : ∀ c ∈ O, (Fix (2 * h) k c).card = k ^ h := by
      intro c hc
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact card_Fix_even_odd c hc
    rw [Finset.sum_congr rfl this, Finset.sum_const, hOcard]
    rfl
  rw [hsumE, hsumO, pow_succ]
  calc h * (k ^ h * k) + h * k ^ h
      = h * k * k ^ h + h * 1 * k ^ h := by
        rw [Nat.mul_assoc, Nat.mul_comm (k ^ h) k, ← Nat.mul_assoc, Nat.mul_one]
    _ = (h * k + h * 1) * k ^ h := (Nat.add_mul _ _ _).symm
    _ = h * (k + 1) * k ^ h := by rw [← Nat.mul_add]

-- Periodicity from two reflections: w is shift-invariant by Δ = (c + n - d) % n
private lemma shift_invariant_of_two_refl {n k : ℕ} {w : Fin n → Fin k} {c d : Fin n}
    (hc : ∀ i, w i = w (reflectedIndex c i)) (hd : ∀ i, w i = w (reflectedIndex d i)) :
    ∀ t (i : Fin n),
      w i = w ⟨(i.val + t * ((c.val + n - d.val) % n)) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
  set Δ := (c.val + n - d.val) % n
  have hstep : ∀ j : Fin n,
      w j = w ⟨(j.val + Δ) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ := by
    intro j
    have h1 := hd j
    have h2 := hc (reflectedIndex d j)
    have h3 : reflectedIndex c (reflectedIndex d j) =
        ⟨(j.val + Δ) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ := by
      apply Fin.ext
      rw [reflectedIndex_comp]
      change (j.val + c.val + n - d.val) % n = (j.val + Δ) % n
      have hj := j.isLt
      have hcn := c.isLt
      have hdn := d.isLt
      have hmod : (j.val + (c.val + n - d.val) % n) % n = (j.val + (c.val + n - d.val)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have heq : j.val + (c.val + n - d.val) = j.val + c.val + n - d.val := by omega
      dsimp only [Δ]
      rw [hmod, heq]
    rw [h1, h2, h3]
  intro t
  induction t with
  | zero =>
    intro i
    simp only [Nat.zero_mul, Nat.add_zero]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt).symm
  | succ t ih =>
    intro i
    rw [ih i]
    have hnext := hstep ⟨(i.val + t * Δ) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    rw [hnext]
    congr 1
    apply Fin.ext
    change ((i.val + t * Δ) % n + Δ) % n = (i.val + (t + 1) * Δ) % n
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : i.val + t * Δ + Δ = i.val + (t + 1) * Δ := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [this]

private lemma const_of_two_refl_prime {p k : ℕ} (hp : Nat.Prime p) {w : Fin p → Fin k}
    {c d : Fin p} (hcd : c ≠ d)
    (hc : ∀ i, w i = w (reflectedIndex c i)) (hd : ∀ i, w i = w (reflectedIndex d i)) :
    ∀ i j : Fin p, w i = w j := by
  have hp0 : 0 < p := hp.pos
  set Δ := (c.val + p - d.val) % p
  have hΔ_pos : 0 < Δ := by
    have h1 := c.isLt; have h2 := d.isLt
    have hne : c.val ≠ d.val := fun h => hcd (Fin.ext h)
    dsimp only [Δ]
    by_cases h : d.val ≤ c.val
    · have : c.val + p - d.val = (c.val - d.val) + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hΔ_lt : Δ < p := Nat.mod_lt _ hp0
  have hnotdvd : ¬ p ∣ Δ := Nat.not_dvd_of_pos_of_lt hΔ_pos hΔ_lt
  let f : Fin p → Fin p := fun t => ⟨(t.val * Δ) % p, Nat.mod_lt _ hp0⟩
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ heq
    have hv : (t₁.val * Δ) % p = (t₂.val * Δ) % p := congrArg Fin.val heq
    apply Fin.ext
    rcases Nat.le_total t₁.val t₂.val with hle | hle
    · have hdvd : p ∣ (t₂.val - t₁.val) * Δ := by
        rw [Nat.sub_mul]
        have h1 := Nat.div_add_mod (t₂.val * Δ) p
        have h2 := Nat.div_add_mod (t₁.val * Δ) p
        have hle' : t₁.val * Δ ≤ t₂.val * Δ := Nat.mul_le_mul_right Δ hle
        exact ⟨t₂.val * Δ / p - t₁.val * Δ / p, by rw [Nat.mul_sub]; omega⟩
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · have hlt : t₂.val - t₁.val < p := by omega
        by_contra hne
        exact Nat.not_dvd_of_pos_of_lt (by omega) hlt h1
      · exact absurd h2 hnotdvd
    · have hdvd : p ∣ (t₁.val - t₂.val) * Δ := by
        rw [Nat.sub_mul]
        have h1 := Nat.div_add_mod (t₁.val * Δ) p
        have h2 := Nat.div_add_mod (t₂.val * Δ) p
        have hle' : t₂.val * Δ ≤ t₁.val * Δ := Nat.mul_le_mul_right Δ hle
        exact ⟨t₁.val * Δ / p - t₂.val * Δ / p, by rw [Nat.mul_sub]; omega⟩
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · have hlt : t₁.val - t₂.val < p := by omega
        by_contra hne
        exact Nat.not_dvd_of_pos_of_lt (by omega) hlt h1
      · exact absurd h2 hnotdvd
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  have hconst0 : ∀ i : Fin p, w ⟨0, hp0⟩ = w i := by
    intro i
    obtain ⟨t, ht⟩ := hf_surj i
    have hshift := shift_invariant_of_two_refl hc hd t ⟨0, hp0⟩
    simp only [Nat.zero_add] at hshift
    exact hshift.trans (congrArg w ht)
  intro i j
  exact (hconst0 i).symm.trans (hconst0 j)

lemma T_prime (p k : ℕ) (hp : Nat.Prime p) (hodd : Odd p) (hk : 1 ≤ k) :
    (T p k : ℤ) = (1 - (p : ℤ)) * (k : ℤ) + (p : ℤ) * (k : ℤ) ^ ((p + 1) / 2) := by
  classical
  have hp0 : 0 < p := hp.pos
  let D : Finset (Fin p → Fin k) :=
    Finset.univ.filter fun w => ∃ c : Fin p, ∀ i, w i = w (reflectedIndex c i)
  let C : Finset (Fin p → Fin k) :=
    Finset.univ.filter fun w => ∀ i j : Fin p, w i = w j
  have hC_sub : C ⊆ D := by
    intro w hw
    simp only [C, D, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨⟨0, hp0⟩, fun i => hw i _⟩
  have hC_card : C.card = k := by
    have : C.card = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun w _ => w ⟨0, hp0⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro w₁ h1 w₂ h2 heq
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        funext i
        rw [h1 i ⟨0, hp0⟩, heq, ← h2 i ⟨0, hp0⟩]
      · intro a _
        exact ⟨fun _ => a, by simp [C], rfl⟩
    rw [this, Finset.card_univ, Fintype.card_fin]
  have hC_sub_Fix : ∀ c : Fin p, C ⊆ Fix p k c := by
    intro c w hw
    simp only [C, Fix, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    intro i; exact hw i _
  have hD_sdiff : D \ C = Finset.univ.biUnion fun c : Fin p => Fix p k c \ C := by
    ext w
    simp only [D, C, Fix, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨c, hc⟩, hnc⟩
      exact ⟨c, hc, hnc⟩
    · rintro ⟨c, hc, hnc⟩
      exact ⟨⟨c, hc⟩, hnc⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin p)) (fun c => Fix p k c \ C) := by
    intro c _ d _ hcd
    change Disjoint (Fix p k c \ C) (Fix p k d \ C)
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Fix, C, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1.2 (const_of_two_refl_prime hp hcd h1.1 h2.1)
  have hcard_sdiff : (D \ C).card = ∑ c : Fin p, (Fix p k c \ C).card := by
    rw [hD_sdiff, Finset.card_biUnion hdisj]
  have hcard_each : ∀ c : Fin p, (Fix p k c \ C).card + k = k ^ ((p + 1) / 2) := by
    intro c
    have h1 := Finset.card_sdiff_add_card_eq_card (hC_sub_Fix c)
    rw [hC_card, card_Fix_odd hodd c] at h1
    exact h1
  have hsum_eq : (D \ C).card + p * k = p * k ^ ((p + 1) / 2) := by
    have h1 : ∑ c : Fin p, ((Fix p k c \ C).card + k) = ∑ _c : Fin p, k ^ ((p + 1) / 2) :=
      Finset.sum_congr rfl fun c _ => hcard_each c
    rw [Finset.sum_add_distrib, ← hcard_sdiff, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hT_eq : T p k = (D \ C).card + k := by
    have h1 := Finset.card_sdiff_add_card_eq_card hC_sub
    rw [hC_card] at h1
    exact h1.symm
  have hnat : T p k + p * k = k + p * k ^ ((p + 1) / 2) := by omega
  have hZ : (T p k : ℤ) + (p : ℤ) * (k : ℤ) = (k : ℤ) + (p : ℤ) * (k : ℤ) ^ ((p + 1) / 2) := by
    have hcast := congrArg (fun x : ℕ => (x : ℤ)) hnat
    have hpow : ∀ a n : ℕ, ((a ^ n : ℕ) : ℤ) = (a : ℤ) ^ n := by
      intro a n
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, pow_succ, Int.natCast_mul, ih]
    simp only [Int.natCast_add, Int.natCast_mul, hpow] at hcast
    exact hcast
  have : (1 - (p : ℤ)) * (k : ℤ) = (k : ℤ) - (p : ℤ) * (k : ℤ) := by
    rw [Int.sub_mul, Int.one_mul]
  rw [this]
  omega

-- Helper: write any 0 < Δ < 2^(m+1) as 2^a * q with q odd and a ≤ m
private lemma exists_shift_half {m Δ : ℕ} (hpos : 0 < Δ) (hlt : Δ < 2 ^ (m + 1)) :
    ∃ t : ℕ, (t * Δ) % (2 ^ (m + 1)) = 2 ^ m := by
  have haux : ∀ n : ℕ, 0 < n → ∃ a q, n = 2 ^ a * q ∧ q % 2 = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hev : n % 2 = 0
      · obtain ⟨a, q, hq, hodd⟩ := ih (n / 2) (by omega) (by omega)
        refine ⟨a + 1, q, ?_, hodd⟩
        rw [pow_succ', Nat.mul_assoc, ← hq]
        omega
      · exact ⟨0, n, by simp, by omega⟩
  obtain ⟨a, q, hΔ, hq⟩ := haux Δ hpos
  have ha_le : a ≤ m := by
    by_contra hgt
    have ha1 : m + 1 ≤ a := by omega
    have h1 : 2 ^ (m + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha1
    have hq1 : 1 ≤ q := by omega
    have h2 : 2 ^ a ≤ 2 ^ a * q := Nat.le_mul_of_pos_right _ hq1
    omega
  refine ⟨2 ^ (m - a), ?_⟩
  have hmul : 2 ^ (m - a) * Δ = 2 ^ m * q := by
    rw [hΔ, ← Nat.mul_assoc, ← pow_add]
    have : m - a + a = m := by omega
    rw [this]
  rw [hmul]
  set r := q / 2
  have hq2 : q = 2 * r + 1 := by omega
  have hrew : 2 ^ m * q = 2 ^ m + (2 ^ (m + 1)) * r := by
    rw [hq2, Nat.mul_add, Nat.mul_one, pow_succ, Nat.add_comm, Nat.mul_assoc]
  rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have : 0 < 2 ^ m := Nat.pow_pos (by omega)
  rw [pow_succ]; omega

private lemma half_periodic_of_two_refl {m k : ℕ} {w : Fin (2 ^ (m + 1)) → Fin k}
    {c d : Fin (2 ^ (m + 1))} (hcd : c ≠ d)
    (hc : ∀ i, w i = w (reflectedIndex c i)) (hd : ∀ i, w i = w (reflectedIndex d i)) :
    ∀ i : Fin (2 ^ (m + 1)),
      w i = w ⟨(i.val + 2 ^ m) % (2 ^ (m + 1)), Nat.mod_lt _ (Nat.pow_pos (by omega))⟩ := by
  have hn0 : 0 < 2 ^ (m + 1) := Nat.pow_pos (by omega)
  set Δ := (c.val + 2 ^ (m + 1) - d.val) % (2 ^ (m + 1))
  have hΔ_pos : 0 < Δ := by
    have h1 := c.isLt; have h2 := d.isLt
    have hne : c.val ≠ d.val := fun h => hcd (Fin.ext h)
    dsimp only [Δ]
    by_cases h : d.val ≤ c.val
    · have : c.val + 2 ^ (m + 1) - d.val = (c.val - d.val) + 2 ^ (m + 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hΔ_lt : Δ < 2 ^ (m + 1) := Nat.mod_lt _ hn0
  obtain ⟨t, ht⟩ := exists_shift_half hΔ_pos hΔ_lt
  intro i
  have hshift := shift_invariant_of_two_refl hc hd t i
  rw [hshift]
  congr 1
  apply Fin.ext
  change (i.val + t * Δ) % (2 ^ (m + 1)) = (i.val + 2 ^ m) % (2 ^ (m + 1))
  rw [Nat.add_mod, ht]
  conv_rhs => rw [Nat.add_mod]
  have hlt2 : 2 ^ m < 2 ^ (m + 1) := by
    have : 0 < 2 ^ m := Nat.pow_pos (by omega)
    rw [pow_succ]; omega
  rw [Nat.mod_eq_of_lt hlt2]

private lemma sum_card_Fix_eq {a b k : ℕ} (hab : a = b) :
    ∑ c : Fin a, (Fix a k c).card = ∑ c : Fin b, (Fix b k c).card := by
  subst hab; rfl

private lemma T_pow2_succ (m k : ℕ) (hm : 1 ≤ m) :
    T (2 ^ (m + 1)) k + 2 * (2 ^ (m - 1) * (k + 1) * k ^ (2 ^ (m - 1))) =
      T (2 ^ m) k + 2 ^ m * (k + 1) * k ^ (2 ^ m) := by
  classical
  set h := 2 ^ m
  have hh : 0 < h := Nat.pow_pos (by omega)
  have hn : 2 ^ (m + 1) = 2 * h := by rw [pow_succ, Nat.mul_comm]
  -- Work directly at 2 * h via transport? Better: keep 2^(m+1) directly!
  let Per : Finset (Fin (2 ^ (m + 1)) → Fin k) :=
    Finset.univ.filter fun w => ∀ i : Fin (2 ^ (m + 1)),
      w i = w ⟨(i.val + 2 ^ m) % (2 ^ (m + 1)), Nat.mod_lt _ (Nat.pow_pos (by omega))⟩
  let D : Finset (Fin (2 ^ (m + 1)) → Fin k) :=
    Finset.univ.filter fun w => ∃ c : Fin (2 ^ (m + 1)), ∀ i, w i = w (reflectedIndex c i)
  let D' : Finset (Fin (2 ^ m) → Fin k) :=
    Finset.univ.filter fun w => ∃ c : Fin (2 ^ m), ∀ i, w i = w (reflectedIndex c i)
  -- Helper: reflection mod 2^(m+1) projects mod 2^m to reflection mod 2^m
  have hrefl_mod : ∀ (c i : Fin (2 ^ (m + 1))),
      (reflectedIndex c i).val % (2 ^ m) =
        (reflectedIndex ⟨c.val % (2 ^ m), Nat.mod_lt _ hh⟩
          ⟨i.val % (2 ^ m), Nat.mod_lt _ hh⟩).val := by
    intro c i
    change ((c.val + 2 ^ (m + 1) - i.val) % (2 ^ (m + 1))) % (2 ^ m) =
      (c.val % (2 ^ m) + 2 ^ m - i.val % (2 ^ m)) % (2 ^ m)
    have hdvd : 2 ^ m ∣ 2 ^ (m + 1) := ⟨2, by rw [pow_succ]⟩
    rw [Nat.mod_mod_of_dvd _ hdvd]
    have hc := c.isLt; have hi := i.isLt
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, Nat.mul_comm]
    set rc := c.val % 2 ^ m
    set ri := i.val % 2 ^ m
    have hrc_lt : rc < 2 ^ m := Nat.mod_lt c.val hh
    have hri_lt : ri < 2 ^ m := Nat.mod_lt i.val hh
    have hsplit : ∀ x < 2 ^ (m + 1), x = x % 2 ^ m ∨ x = 2 ^ m + x % 2 ^ m := by
      intro x hx
      by_cases hlt : x < 2 ^ m
      · exact Or.inl (Nat.mod_eq_of_lt hlt).symm
      · right
        have hadd : x = (x - 2 ^ m) + 2 ^ m := by omega
        have hmod : x % 2 ^ m = x - 2 ^ m := by
          conv_lhs => rw [hadd]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    rcases hsplit c.val hc with hce | hce <;> rcases hsplit i.val hi with hie | hie
    · conv_lhs => rw [hce, hie]
      have : rc + 2 ^ (m + 1) - ri = (rc + 2 ^ m - ri) + 2 ^ m := by omega
      rw [this, Nat.add_mod_right]
    · conv_lhs => rw [hce, hie]
      have : rc + 2 ^ (m + 1) - (2 ^ m + ri) = rc + 2 ^ m - ri := by omega
      rw [this]
    · conv_lhs => rw [hce, hie]
      have : 2 ^ m + rc + 2 ^ (m + 1) - ri = (rc + 2 ^ m - ri) + 2 ^ m + 2 ^ m := by omega
      rw [this, Nat.add_mod_right, Nat.add_mod_right]
    · conv_lhs => rw [hce, hie]
      have : 2 ^ m + rc + 2 ^ (m + 1) - (2 ^ m + ri) = (rc + 2 ^ m - ri) + 2 ^ m := by omega
      rw [this, Nat.add_mod_right]
  -- A half-periodic word is uniquely determined by its restriction to Fin (2^m)
  have hper_mod : ∀ w ∈ Per, ∀ i : Fin (2 ^ (m + 1)),
      w i = w ⟨i.val % (2 ^ m), Nat.lt_trans (Nat.mod_lt _ hh) (by rw [hn]; omega)⟩ := by
    intro w hw i
    simp only [Per, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    by_cases hlt : i.val < 2 ^ m
    · congr 1; exact Fin.ext (Nat.mod_eq_of_lt hlt).symm
    · have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, Nat.mul_comm]
      have hilt := i.isLt
      have hmod : i.val % 2 ^ m = i.val - 2 ^ m := by
        have hadd : i.val = (i.val - 2 ^ m) + 2 ^ m := by omega
        conv_lhs => rw [hadd]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hadd : (i.val + 2 ^ m) % (2 ^ (m + 1)) = i.val - 2 ^ m := by
        have hsum : i.val + 2 ^ m = (i.val - 2 ^ m) + 2 ^ (m + 1) := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hw i]
      congr 1; apply Fin.ext
      change (i.val + 2 ^ m) % 2 ^ (m + 1) = i.val % 2 ^ m
      rw [hadd, hmod]
  -- Bijection (D ∩ Per) ≃ D'
  have hDPer_card : (D ∩ Per).card = D'.card := by
    refine Finset.card_bij
      (fun w _ => fun i : Fin (2 ^ m) => w ⟨i.val, Nat.lt_trans i.isLt (by rw [hn]; omega)⟩)
      ?_ ?_ ?_
    · intro w hw
      simp only [D, Per, D', Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with ⟨⟨c, hc⟩, hper⟩
      refine ⟨⟨c.val % (2 ^ m), Nat.mod_lt _ hh⟩, fun i => ?_⟩
      have h1 := hc ⟨i.val, Nat.lt_trans i.isLt (by rw [hn]; omega)⟩
      rw [h1]
      have h2 := hper_mod w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hper⟩)
        (reflectedIndex c ⟨i.val, Nat.lt_trans i.isLt (by rw [hn]; omega)⟩)
      rw [h2]
      congr 1
      apply Fin.ext
      have h3 := hrefl_mod c ⟨i.val, Nat.lt_trans i.isLt (by rw [hn]; omega)⟩
      have h4 : (⟨i.val % 2 ^ m, Nat.mod_lt _ hh⟩ : Fin (2 ^ m)) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [h4] at h3
      exact h3
    · intro w₁ h1 w₂ h2 heq
      simp only [Finset.mem_inter] at h1 h2
      funext i
      rw [hper_mod w₁ h1.2 i, hper_mod w₂ h2.2 i]
      exact congrFun heq ⟨i.val % (2 ^ m), Nat.mod_lt _ hh⟩
    · intro v hv
      simp only [D', Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hv with ⟨c', hc'⟩
      let w : Fin (2 ^ (m + 1)) → Fin k := fun i => v ⟨i.val % (2 ^ m), Nat.mod_lt _ hh⟩
      have hwPer : w ∈ Per := by
        simp only [Per, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        dsimp only [w]
        congr 1; apply Fin.ext
        change i.val % 2 ^ m = (i.val + 2 ^ m) % 2 ^ (m + 1) % 2 ^ m
        have hdvd : 2 ^ m ∣ 2 ^ (m + 1) := ⟨2, by rw [pow_succ]⟩
        rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod_right]
      have hwD : w ∈ D := by
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨c'.val, Nat.lt_trans c'.isLt (by rw [hn]; omega)⟩, fun i => ?_⟩
        dsimp only [w]
        rw [hc' ⟨i.val % (2 ^ m), Nat.mod_lt _ hh⟩]
        congr 1; apply Fin.ext
        have h3 := hrefl_mod ⟨c'.val, Nat.lt_trans c'.isLt (by rw [hn]; omega)⟩ i
        have h4 : (⟨c'.val % 2 ^ m, Nat.mod_lt _ hh⟩ : Fin (2 ^ m)) = c' :=
          Fin.ext (Nat.mod_eq_of_lt c'.isLt)
        rw [h4] at h3
        exact h3.symm
      refine ⟨w, Finset.mem_inter.mpr ⟨hwD, hwPer⟩, ?_⟩
      funext i
      dsimp only [w]
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  -- For each c : Fin (2^(m+1)), (Fix (2^(m+1)) k c ∩ Per).card = (Fix (2^m) k ⟨c % 2^m, _⟩).card
  have hFixPer_card : ∀ c : Fin (2 ^ (m + 1)),
      (Fix (2 ^ (m + 1)) k c ∩ Per).card =
        (Fix (2 ^ m) k ⟨c.val % (2 ^ m), Nat.mod_lt _ hh⟩).card := by
    intro c
    refine Finset.card_bij
      (fun w _ => fun i : Fin (2 ^ m) => w ⟨i.val, Nat.lt_trans i.isLt (by rw [hn]; omega)⟩)
      ?_ ?_ ?_
    · intro w hw
      simp only [Fix, Per, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      intro i
      rw [hw.1 ⟨i.val, Nat.lt_trans i.isLt (by rw [hn]; omega)⟩]
      rw [hper_mod w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw.2⟩)
        (reflectedIndex c ⟨i.val, Nat.lt_trans i.isLt (by rw [hn]; omega)⟩)]
      congr 1; apply Fin.ext
      have h3 := hrefl_mod c ⟨i.val, Nat.lt_trans i.isLt (by rw [hn]; omega)⟩
      have h4 : (⟨i.val % 2 ^ m, Nat.mod_lt _ hh⟩ : Fin (2 ^ m)) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [h4] at h3
      exact h3
    · intro w₁ h1 w₂ h2 heq
      simp only [Finset.mem_inter] at h1 h2
      funext i
      rw [hper_mod w₁ h1.2 i, hper_mod w₂ h2.2 i]
      exact congrFun heq ⟨i.val % (2 ^ m), Nat.mod_lt _ hh⟩
    · intro v hv
      simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      let w : Fin (2 ^ (m + 1)) → Fin k := fun i => v ⟨i.val % (2 ^ m), Nat.mod_lt _ hh⟩
      have hwPer : w ∈ Per := by
        simp only [Per, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i; dsimp only [w]; congr 1; apply Fin.ext
        change i.val % 2 ^ m = (i.val + 2 ^ m) % 2 ^ (m + 1) % 2 ^ m
        have hdvd : 2 ^ m ∣ 2 ^ (m + 1) := ⟨2, by rw [pow_succ]⟩
        rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod_right]
      have hwFix : w ∈ Fix (2 ^ (m + 1)) k c := by
        simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i; dsimp only [w]
        rw [hv ⟨i.val % (2 ^ m), Nat.mod_lt _ hh⟩]
        congr 1; apply Fin.ext
        exact (hrefl_mod c i).symm
      refine ⟨w, Finset.mem_inter.mpr ⟨hwFix, hwPer⟩, ?_⟩
      funext i; dsimp only [w]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  -- Disjoint union for D \ Per
  have hD_sdiff : D \ Per = Finset.univ.biUnion fun c : Fin (2 ^ (m + 1)) => Fix (2 ^ (m + 1)) k c \ Per := by
    ext w
    simp only [D, Fix, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨c, hc⟩, hnp⟩; exact ⟨c, hc, hnp⟩
    · rintro ⟨c, hc, hnp⟩; exact ⟨⟨c, hc⟩, hnp⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (2 ^ (m + 1))))
      (fun c => Fix (2 ^ (m + 1)) k c \ Per) := by
    intro c _ d _ hcd
    change Disjoint (Fix (2 ^ (m + 1)) k c \ Per) (Fix (2 ^ (m + 1)) k d \ Per)
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Fix, Per, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1.2 (half_periodic_of_two_refl hcd h1.1 h2.1)
  have hcard_sdiff : (D \ Per).card = ∑ c : Fin (2 ^ (m + 1)), (Fix (2 ^ (m + 1)) k c \ Per).card := by
    rw [hD_sdiff, Finset.card_biUnion hdisj]
  have hsplit_D : (D \ Per).card + (D ∩ Per).card = D.card := Finset.card_sdiff_add_card_inter D Per
  have hsplit_Fix : ∀ c : Fin (2 ^ (m + 1)),
      (Fix (2 ^ (m + 1)) k c \ Per).card + (Fix (2 ^ (m + 1)) k c ∩ Per).card =
        (Fix (2 ^ (m + 1)) k c).card := fun c => Finset.card_sdiff_add_card_inter _ _
  have hsum_split : (D \ Per).card + ∑ c : Fin (2 ^ (m + 1)), (Fix (2 ^ (m + 1)) k c ∩ Per).card =
      ∑ c : Fin (2 ^ (m + 1)), (Fix (2 ^ (m + 1)) k c).card := by
    rw [hcard_sdiff, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => hsplit_Fix c
  -- Compute ∑ c : Fin (2^(m+1)), (Fix (2^(m+1)) k c).card
  have hsum_top : ∑ c : Fin (2 ^ (m + 1)), (Fix (2 ^ (m + 1)) k c).card =
      2 ^ m * (k + 1) * k ^ (2 ^ m) := by
    rw [sum_card_Fix_eq hn, sum_card_Fix_even (h := 2 ^ m) (k := k) hh]
  -- Compute ∑ c : Fin (2^(m+1)), (Fix (2^(m+1)) k c ∩ Per).card = 2 * ∑ c' : Fin (2^m), (Fix (2^m) k c').card
  have hsum_bot : ∑ c : Fin (2 ^ (m + 1)), (Fix (2 ^ (m + 1)) k c ∩ Per).card =
      2 * (2 ^ (m - 1) * (k + 1) * k ^ (2 ^ (m - 1))) := by
    simp_rw [hFixPer_card]
    let L : Finset (Fin (2 ^ (m + 1))) := Finset.univ.filter fun c => c.val < 2 ^ m
    let R : Finset (Fin (2 ^ (m + 1))) := Finset.univ.filter fun c => 2 ^ m ≤ c.val
    have hdisjLR : Disjoint L R := by
      rw [Finset.disjoint_left]; intro c h1 h2
      simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hunLR : L ∪ R = Finset.univ := by
      ext c; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    rw [← hunLR, Finset.sum_union hdisjLR]
    have hsumL : ∑ c ∈ L, (Fix (2 ^ m) k ⟨c.val % 2 ^ m, Nat.mod_lt _ hh⟩).card =
        ∑ c' : Fin (2 ^ m), (Fix (2 ^ m) k c').card := by
      refine Finset.sum_bij (fun c hc => ⟨c.val % 2 ^ m, Nat.mod_lt _ hh⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro _ _; exact Finset.mem_univ _
      · intro c₁ h1 c₂ h2 heq
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hv : c₁.val % 2 ^ m = c₂.val % 2 ^ m := congrArg Fin.val heq
        rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
        exact Fin.ext hv
      · intro c' _
        refine ⟨⟨c'.val, Nat.lt_trans c'.isLt (by rw [hn]; omega)⟩, by simp [L, c'.isLt], ?_⟩
        exact Fin.ext (Nat.mod_eq_of_lt c'.isLt)
    have hsumR : ∑ c ∈ R, (Fix (2 ^ m) k ⟨c.val % 2 ^ m, Nat.mod_lt _ hh⟩).card =
        ∑ c' : Fin (2 ^ m), (Fix (2 ^ m) k c').card := by
      refine Finset.sum_bij (fun c hc => ⟨c.val % 2 ^ m, Nat.mod_lt _ hh⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro _ _; exact Finset.mem_univ _
      · intro c₁ h1 c₂ h2 heq
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hv : c₁.val % 2 ^ m = c₂.val % 2 ^ m := congrArg Fin.val heq
        have hc1 := c₁.isLt; have hc2 := c₂.isLt
        have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, Nat.mul_comm]
        have hm1 : c₁.val % 2 ^ m = c₁.val - 2 ^ m := by
          have hadd : c₁.val = (c₁.val - 2 ^ m) + 2 ^ m := by omega
          conv_lhs => rw [hadd]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hm2 : c₂.val % 2 ^ m = c₂.val - 2 ^ m := by
          have hadd : c₂.val = (c₂.val - 2 ^ m) + 2 ^ m := by omega
          conv_lhs => rw [hadd]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm1, hm2] at hv
        exact Fin.ext (by omega)
      · intro c' _
        refine ⟨⟨c'.val + 2 ^ m, by rw [hn]; omega⟩, by simp [R], ?_⟩
        apply Fin.ext
        change (c'.val + 2 ^ m) % 2 ^ m = c'.val
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt c'.isLt]
    rw [hsumL, hsumR, ← two_mul]
    have hm_eq : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, Nat.mul_comm]
    rw [sum_card_Fix_eq hm_eq, sum_card_Fix_even (h := 2 ^ (m - 1)) (k := k) (Nat.pow_pos (by omega))]
  change D.card + 2 * (2 ^ (m - 1) * (k + 1) * k ^ (2 ^ (m - 1))) =
    D'.card + 2 ^ m * (k + 1) * k ^ (2 ^ m)
  rw [← hDPer_card, ← hsplit_D, ← hsum_bot, ← hsum_top] at *
  omega

private lemma natCast_pow_int (a n : ℕ) : ((a ^ n : ℕ) : ℤ) = (a : ℤ) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, Int.natCast_mul, ih]

private lemma T_two (k : ℕ) : T 2 k = k ^ 2 := by
  classical
  have hall : (Finset.univ.filter fun w : Fin 2 → Fin k =>
      ∃ c : Fin 2, ∀ i : Fin 2, w i = w (reflectedIndex c i)) = Finset.univ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    refine ⟨⟨0, by omega⟩, fun i => ?_⟩
    rcases i with ⟨i, hi⟩
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · congr 1; apply Fin.ext; simp [reflectedIndex]
    · congr 1
  unfold T
  rw [hall]
  have hbij : (Finset.univ : Finset (Fin 2 → Fin k)).card =
      (Finset.univ : Finset ({i : Fin 2 // i ∈ (Finset.univ : Finset (Fin 2))} → Fin k)).card := by
    refine Finset.card_bij (fun f _ x => f x.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ _ f₂ _ heq; funext i; exact congrFun heq ⟨i, Finset.mem_univ i⟩
    · intro g _; exact ⟨fun i => g ⟨i, Finset.mem_univ i⟩, Finset.mem_univ _, rfl⟩
  rw [hbij, card_fun_sub, Finset.card_univ, Fintype.card_fin]

lemma T_pow2 (m k : ℕ) (hm : 1 ≤ m) :
    (T (2 ^ m) k : ℤ) =
      1 + ((k : ℤ) + 1) *
        ((2 : ℤ) ^ (m - 1) * (k : ℤ) ^ (2 ^ (m - 1)) - 1 -
          ∑ s ∈ Finset.range (m - 1), (2 : ℤ) ^ s * (k : ℤ) ^ (2 ^ s)) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  induction r with
  | zero =>
    simp only [Nat.zero_add, Nat.sub_self, pow_one, pow_zero, Finset.range_zero,
      Finset.sum_empty, sub_zero, one_mul, T_two]
    have hk2 : ((k ^ 2 : ℕ) : ℤ) = (k : ℤ) * (k : ℤ) := by
      rw [pow_two, Int.natCast_mul]
    rw [hk2, Int.mul_sub, Int.add_mul, Int.one_mul, Int.mul_one]
    omega
  | succ r ih =>
    have hrec := T_pow2_succ (r + 1) k (by omega)
    have hrecZ : (T (2 ^ (r + 2)) k : ℤ) +
        2 * ((2 : ℤ) ^ r * ((k : ℤ) + 1) * (k : ℤ) ^ (2 ^ r)) =
        (T (2 ^ (r + 1)) k : ℤ) +
        (2 : ℤ) ^ (r + 1) * ((k : ℤ) + 1) * (k : ℤ) ^ (2 ^ (r + 1)) := by
      have hsub : r + 1 - 1 = r := by omega
      rw [hsub] at hrec
      have hcast := congrArg (fun x : ℕ => (x : ℤ)) hrec
      simp only [Int.natCast_add, Int.natCast_mul, natCast_pow_int] at hcast
      exact hcast
    have hih := ih (by omega)
    simp only [Nat.add_sub_cancel] at hih ⊢
    rw [Finset.sum_range_succ]
    set S : ℤ := ∑ s ∈ Finset.range r, (2 : ℤ) ^ s * (k : ℤ) ^ (2 ^ s)
    set A : ℤ := (2 : ℤ) ^ r * (k : ℤ) ^ (2 ^ r)
    set B : ℤ := (2 : ℤ) ^ (r + 1) * (k : ℤ) ^ (2 ^ (r + 1))
    have hih' : (T (2 ^ (r + 1)) k : ℤ) = 1 + ((k : ℤ) + 1) * (A - 1 - S) := hih
    have hA_eq : 2 * ((2 : ℤ) ^ r * ((k : ℤ) + 1) * (k : ℤ) ^ (2 ^ r)) = ((k : ℤ) + 1) * (2 * A) := by
      dsimp only [A]
      calc 2 * ((2 : ℤ) ^ r * ((k : ℤ) + 1) * (k : ℤ) ^ (2 ^ r))
          = 2 * (((k : ℤ) + 1) * (2 : ℤ) ^ r * (k : ℤ) ^ (2 ^ r)) := by
            rw [Int.mul_comm ((2 : ℤ) ^ r) ((k : ℤ) + 1)]
        _ = 2 * (((k : ℤ) + 1) * ((2 : ℤ) ^ r * (k : ℤ) ^ (2 ^ r))) := by
            rw [Int.mul_assoc]
        _ = ((k : ℤ) + 1) * (2 * ((2 : ℤ) ^ r * (k : ℤ) ^ (2 ^ r))) := by
            rw [Int.mul_left_comm]
    have hB_eq : (2 : ℤ) ^ (r + 1) * ((k : ℤ) + 1) * (k : ℤ) ^ (2 ^ (r + 1)) = ((k : ℤ) + 1) * B := by
      dsimp only [B]
      rw [Int.mul_comm ((2 : ℤ) ^ (r + 1)) ((k : ℤ) + 1), Int.mul_assoc]
    have hdiff : ((k : ℤ) + 1) * (B - 1 - (S + A)) =
        ((k : ℤ) + 1) * (A - 1 - S) + ((k : ℤ) + 1) * B - ((k : ℤ) + 1) * (2 * A) := by
      rw [← Int.mul_add, ← Int.mul_sub]
      congr 1
      omega
    rw [hA_eq, hB_eq, hih'] at hrecZ
    change (T (2 ^ (r + 2)) k : ℤ) = 1 + ((k : ℤ) + 1) * (B - 1 - (S + A))
    rw [hdiff]
    omega

end OMA_oeis_a284873

theorem OMA.solution : type_of% @OMA.S_oeis_a284873.main :=
  ⟨fun p k hp hodd hk => OMA_oeis_a284873.T_prime p k hp hodd hk,
   fun m k hm _ => OMA_oeis_a284873.T_pow2 m k hm⟩
