import OMAStatements.S_mo_228385
import Mathlib

open Finset

namespace Aux228385
open OMA.S_mo_228385

lemma sum_cons {m n : ℕ} (f : (Fin (n + 1) → Fin m) → ℝ) :
    ∑ w, f w = ∑ x : Fin m, ∑ t : Fin n → Fin m, f (Fin.cons x t) := by
  rw [← Fintype.sum_prod_type']
  exact ((Fin.consEquiv (fun _ => Fin m)).sum_comp f).symm

lemma weight_succ {m n : ℕ} (P : Fin m → Fin m → ℝ) (p : Fin m → ℝ) (w : Fin (n + 1) → Fin m) :
    weight P (n + 1) p w = p (w 0) * weight P n (P (w 0)) (Fin.tail w) := rfl

lemma weight_nonneg {m : ℕ} (P : Fin m → Fin m → ℝ) (hP : ∀ x y, 0 ≤ P x y) :
    ∀ (n : ℕ) (p : Fin m → ℝ), (∀ x, 0 ≤ p x) → ∀ w : Fin n → Fin m, 0 ≤ weight P n p w := by
  intro n
  induction n with
  | zero => intro p hp w; exact zero_le_one
  | succ n ih =>
    intro p hp w
    rw [weight_succ]
    exact mul_nonneg (hp _) (ih _ (hP _) _)

lemma weight_sum {m : ℕ} (P : Fin m → Fin m → ℝ) (hP1 : ∀ x, ∑ y, P x y = 1) :
    ∀ (n : ℕ) (p : Fin m → ℝ), ∑ x, p x = 1 → ∑ w : Fin n → Fin m, weight P n p w = 1 := by
  intro n
  induction n with
  | zero =>
    intro p hp
    rw [Fintype.sum_unique]
    rfl
  | succ n ih =>
    intro p hp
    rw [sum_cons]
    simp only [weight_succ, Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum]
    simp only [fun x => ih (P x) (hP1 x), mul_one]
    exact hp

lemma count_iff {m n : ℕ} (g : Fin n → Fin m) (hg : Monotone g) (D : Fin m → Prop)
    [DecidablePred D] (hD : ∀ x y, x ≤ y → D y → D x) (j : Fin n) :
    j.val + 1 ≤ (Finset.univ.filter (fun k => D (g k))).card ↔ D (g j) := by
  constructor
  · intro h
    by_contra hn
    have hsub : Finset.univ.filter (fun k => D (g k)) ⊆ Finset.Iio j := by
      intro k hk
      rw [Finset.mem_filter] at hk
      rw [Finset.mem_Iio]
      by_contra hkj
      exact hn (hD _ _ (hg (not_lt.mp hkj)) hk.2)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega
  · intro h
    have hsub : Finset.Iic j ⊆ Finset.univ.filter (fun k => D (g k)) := by
      intro k hk
      rw [Finset.mem_Iic] at hk
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hD _ _ (hg hk) h⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega

lemma visits_iff {m n : ℕ} (w : Fin n → Fin m) (C : Fin m → Bool)
    (hC : ∀ x y, x ≤ y → C y = true → C x = true) (j : Fin n) :
    j.val + 1 ≤ visits C w ↔ C (kth w j) = true := by
  have e : visits C w =
      (Finset.univ.filter (fun k => C ((w ∘ Tuple.sort w) k) = true)).card := by
    unfold visits
    rw [Finset.card_filter]
    exact (Equiv.sum_comp (Tuple.sort w) (fun s => if C (w s) = true then 1 else 0)).symm
  rw [e]
  exact count_iff (w ∘ Tuple.sort w) (Tuple.monotone_sort w) (fun y => C y = true) hC j

lemma threshold_succ {m n : ℕ} (P : Fin m → Fin m → ℝ) (C : Fin m → Bool) (p : Fin m → ℝ)
    (B : Fin (n + 1) → Fin m → Bool) (r : ℕ) :
    threshold P C (n + 1) p B r = ∑ x, if B 0 x = true then
      p x * threshold P C n (P x) (Fin.tail B) (r - (if C x = true then 1 else 0)) else 0 := rfl

lemma threshold_eq {m : ℕ} (P : Fin m → Fin m → ℝ) (C : Fin m → Bool) :
    ∀ (n : ℕ) (p : Fin m → ℝ) (B : Fin n → Fin m → Bool) (r : ℕ),
      threshold P C n p B r = ∑ w : Fin n → Fin m,
        if (∀ s, B s (w s) = true) ∧ r ≤ visits C w then weight P n p w else 0 := by
  intro n
  induction n with
  | zero =>
    intro p B r
    rw [Fintype.sum_unique]
    simp [threshold, weight, visits]
  | succ n ih =>
    intro p B r
    rw [sum_cons, threshold_succ]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hB : B 0 x = true
    · rw [if_pos hB, ih, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      have hv : visits C (Fin.cons x t : Fin (n + 1) → Fin m) =
          (if C x = true then 1 else 0) + visits C t := by
        unfold visits
        rw [Fin.sum_univ_succ]
        simp
      have hall : (∀ s, B s ((Fin.cons x t : Fin (n + 1) → Fin m) s) = true) ↔
          ∀ s, Fin.tail B s (t s) = true := by
        rw [Fin.forall_fin_succ]
        simp [hB, Fin.tail]
      rw [weight_succ, hv]
      simp only [Fin.cons_zero, Fin.tail_cons]
      generalize (if C x = true then 1 else 0 : ℕ) = c
      by_cases h1 : (∀ s, Fin.tail B s (t s) = true) ∧ r - c ≤ visits C t
      · rw [if_pos h1, if_pos ⟨hall.2 h1.1, by omega⟩]
      · rw [if_neg h1, if_neg (fun h => h1 ⟨hall.1 h.1, by omega⟩), mul_zero]
    · rw [if_neg hB]
      symm
      apply Finset.sum_eq_zero
      intro t _
      rw [if_neg]
      intro h
      exact hB (by simpa using h.1 0)

lemma rankMass_eq {m n : ℕ} (p : Fin m → ℝ) (P : Fin m → Fin m → ℝ)
    (B : Fin n → Fin m → Bool) (j : Fin n) (i : Fin m) :
    rankMass p P B j i = ∑ w : Fin n → Fin m,
      if (∀ s, B s (w s) = true) ∧ kth w j = i then weight P n p w else 0 := by
  unfold rankMass
  rw [threshold_eq, threshold_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have h1 := visits_iff w (fun x => decide (x ≤ i))
    (by intro x y hxy hy; simp only [decide_eq_true_eq] at *; exact hxy.trans hy) j
  have h2 := visits_iff w (fun x => decide (x < i))
    (by intro x y hxy hy; simp only [decide_eq_true_eq] at *; exact lt_of_le_of_lt hxy hy) j
  simp only [decide_eq_true_eq] at h1 h2
  by_cases hB : ∀ s, B s (w s) = true
  · by_cases hk : kth w j = i
    · have a1 : j.val + 1 ≤ visits (fun x => decide (x ≤ i)) w := h1.2 hk.le
      have a2 : ¬ j.val + 1 ≤ visits (fun x => decide (x < i)) w :=
        fun h => (ne_of_lt (h2.1 h)) hk
      rw [if_pos ⟨hB, a1⟩, if_neg (fun h => a2 h.2), if_pos ⟨hB, hk⟩, sub_zero]
    · by_cases hl : kth w j < i
      · rw [if_pos ⟨hB, h1.2 hl.le⟩, if_pos ⟨hB, h2.2 hl⟩, if_neg (fun h => hk h.2), sub_self]
      · have a1 : ¬ j.val + 1 ≤ visits (fun x => decide (x ≤ i)) w :=
          fun h => hl (lt_of_le_of_ne (h1.1 h) hk)
        rw [if_neg (fun h => a1 h.2), if_neg (fun h => hl (h2.1 h.2)), if_neg (fun h => hk h.2),
          sub_zero]
  · rw [if_neg (fun h => hB h.1), if_neg (fun h => hB h.1), if_neg (fun h => hB h.1), sub_zero]

end Aux228385

open Aux228385 OMA.S_mo_228385 in
theorem OMA.solution : type_of% @OMA.S_mo_228385.main := by
  intro m n p P hp hp1 hP hP1 j t
  refine ⟨weight_nonneg P hP n p hp, weight_sum P hP1 n p hp1, ?_, ?_⟩
  · intro i
    rw [rankMass_eq]
    unfold pathProb
    refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases hk : kth w j = i
    · rw [if_pos hk, if_pos ⟨fun _ => rfl, hk⟩]
    · rw [if_neg hk, if_neg (fun h => hk h.2)]
  · simp only [rankMass_eq]
    rw [Finset.sum_comm]
    unfold pathProb
    refine Finset.sum_congr rfl (fun w _ => ?_)
    have hall : ∀ i, (∀ s, atState t i s (w s) = true) ↔ w t = i := by
      intro i
      constructor
      · intro h
        have := h t
        simpa [atState] using this
      · intro h s
        by_cases hs : s = t
        · subst hs; simp [atState, h]
        · simp [atState, hs]
    by_cases hk : w t = kth w j
    · rw [if_pos hk, Finset.sum_eq_single (w t)]
      · rw [if_pos ⟨(hall _).2 rfl, hk.symm⟩]
      · intro i _ hi
        rw [if_neg]
        intro h
        exact hi ((hall i).1 h.1).symm
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [if_neg hk]
      symm
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg]
      intro h
      exact hk (((hall i).1 h.1).trans h.2.symm)
