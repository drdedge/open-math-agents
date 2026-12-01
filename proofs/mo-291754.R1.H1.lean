import OMAReductions.R_mo_291754_R1

open OMA.S_mo_291754

private def pts100 : List (ℤ × ℤ × ℤ) := [
  (-8, -3, -1),
  (-8, -3, 1),
  (-8, -1, -3),
  (-8, -1, 3),
  (-8, 1, -3),
  (-8, 1, 3),
  (-8, 3, -1),
  (-8, 3, 1),
  (-7, -5, 0),
  (-7, -4, -3),
  (-7, -4, 3),
  (-7, -3, -4),
  (-7, -3, 4),
  (-7, 0, -5),
  (-7, 0, 5),
  (-7, 3, -4),
  (-7, 3, 4),
  (-7, 4, -3),
  (-7, 4, 3),
  (-7, 5, 0),
  (-5, -7, 0),
  (-5, 0, -7),
  (-5, 0, 7),
  (-5, 7, 0),
  (-4, -7, -3),
  (-4, -7, 3),
  (-4, -3, -7),
  (-4, -3, 7),
  (-4, 3, -7),
  (-4, 3, 7),
  (-4, 7, -3),
  (-4, 7, 3),
  (-3, -8, -1),
  (-3, -8, 1),
  (-3, -7, -4),
  (-3, -7, 4),
  (-3, -4, -7),
  (-3, -4, 7),
  (-3, -1, -8),
  (-3, -1, 8),
  (-3, 1, -8),
  (-3, 1, 8),
  (-3, 4, -7),
  (-3, 4, 7),
  (-3, 7, -4),
  (-3, 7, 4),
  (-3, 8, -1),
  (-3, 8, 1),
  (-1, -8, -3),
  (-1, -8, 3),
  (-1, -3, -8),
  (-1, -3, 8),
  (-1, 3, -8),
  (-1, 3, 8),
  (-1, 8, -3),
  (-1, 8, 3),
  (0, -7, -5),
  (0, -7, 5),
  (0, -5, -7),
  (0, -5, 7),
  (0, 5, -7),
  (0, 5, 7),
  (0, 7, -5),
  (0, 7, 5),
  (1, -8, -3),
  (1, -8, 3),
  (1, -3, -8),
  (1, -3, 8),
  (1, 3, -8),
  (1, 3, 8),
  (1, 8, -3),
  (1, 8, 3),
  (3, -8, -1),
  (3, -8, 1),
  (3, -7, -4),
  (3, -7, 4),
  (3, -4, -7),
  (3, -4, 7),
  (3, -1, -8),
  (3, -1, 8),
  (3, 1, -8),
  (3, 1, 8),
  (3, 4, -7),
  (3, 4, 7),
  (3, 7, -4),
  (3, 7, 4),
  (3, 8, -1),
  (3, 8, 1),
  (4, -7, -3),
  (4, -7, 3),
  (4, -3, -7),
  (4, -3, 7),
  (4, 3, -7),
  (4, 3, 7),
  (4, 7, -3),
  (4, 7, 3),
  (5, -7, 0),
  (5, 0, -7),
  (5, 0, 7),
  (5, 7, 0)
]

private def lexLt (a b : ℤ × ℤ × ℤ) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2))))

private lemma lexLt_trans : ∀ a b c, lexLt a b = true → lexLt b c = true → lexLt a c = true := by
  intro a b c h1 h2
  simp only [lexLt, decide_eq_true_eq] at h1 h2 ⊢
  omega

private lemma lexLt_irrefl : ∀ a, lexLt a a = false := by
  intro a
  simp only [lexLt, decide_eq_false_iff_not]
  omega

private def isSorted : List (ℤ × ℤ × ℤ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => lexLt a b && isSorted (b :: t)

private lemma nodup_of_isSorted : ∀ l, isSorted l = true → l.Nodup := by
  have hmem : ∀ l a, isSorted (a :: l) = true → ∀ b ∈ l, lexLt a b = true := by
    intro l
    induction l with
    | nil => intro a _ b hb; simp at hb
    | cons c t ih =>
      intro a h b hb
      unfold isSorted at h
      rw [Bool.and_eq_true] at h
      rcases List.mem_cons.mp hb with rfl | hbt
      · exact h.1
      · exact lexLt_trans a c b h.1 (ih c h.2 b hbt)
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a t ih =>
    intro h
    rw [List.nodup_cons]
    constructor
    · intro ha
      have := hmem t a h a ha
      rw [lexLt_irrefl] at this
      cases this
    · cases t with
      | nil => exact List.nodup_nil
      | cons c t' =>
        unfold isSorted at h
        rw [Bool.and_eq_true] at h
        exact ih h.2

private lemma pts100_sorted : isSorted pts100 = true := by decide +kernel
private lemma pts100_len : pts100.length = 100 := by decide +kernel
private lemma pts100_on : pts100.all (fun p => decide (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 74)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_291754_R1.H1 := by
  refine ⟨Real.sqrt_nonneg 74, ?_⟩
  have hfin : (spherePoints (Real.sqrt 74)).Finite := by
    let B : Finset (ℤ × ℤ × ℤ) :=
      Finset.Icc (-9 : ℤ) 9 ×ˢ (Finset.Icc (-9 : ℤ) 9 ×ˢ Finset.Icc (-9 : ℤ) 9)
    refine B.finite_toSet.subset fun p hp => ?_
    have heq : (p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2 = 74 := by
      simpa [spherePoints, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 74)] using hp
    have hint : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 74 := by exact_mod_cast heq
    have h1 : -9 ≤ p.1 ∧ p.1 ≤ 9 := by constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
    have h2 : -9 ≤ p.2.1 ∧ p.2.1 ≤ 9 := by constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
    have h3 : -9 ≤ p.2.2 ∧ p.2.2 ≤ 9 := by constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
    simp only [B, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    exact ⟨h1, h2, h3⟩
  let S : Finset (ℤ × ℤ × ℤ) := pts100.toFinset
  have hScard : S.card = 100 := by
    rw [List.toFinset_card_of_nodup (nodup_of_isSorted pts100 pts100_sorted), pts100_len]
  have hsub : (S : Set (ℤ × ℤ × ℤ)) ⊆ spherePoints (Real.sqrt 74) := by
    intro p hp
    have hmem : p ∈ pts100 := List.mem_toFinset.mp hp
    have hon : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 74 :=
      of_decide_eq_true (List.all_eq_true.mp pts100_on p hmem)
    change (p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2 = (Real.sqrt 74) ^ 2
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 74)]
    exact_mod_cast hon
  calc 100 = S.card := hScard.symm
    _ = (S : Set (ℤ × ℤ × ℤ)).ncard := (Set.ncard_coe_finset S).symm
    _ ≤ (spherePoints (Real.sqrt 74)).ncard := Set.ncard_le_ncard hsub hfin
