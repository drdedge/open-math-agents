import OMAStatements.S_mo_408765
import Mathlib

namespace OMA_mo_408765

open Finset OMA.S_mo_408765

private def descents {w : ℕ} (p : Tour w) : Finset (Fin (w + 1)) :=
  (Finset.univ.filter fun i : Fin w => p i.succ < p i.castSucc).image (fun i : Fin w => p i.castSucc)

private lemma mem_descents_iff {w : ℕ} (p : Tour w) (x : Fin (w + 1)) :
    x ∈ descents p ↔ ∃ i : Fin w, p i.succ < p i.castSucc ∧ p i.castSucc = x := by
  simp [descents]

private lemma last_not_mem_descents {w : ℕ} (p : Tour w) :
    p (Fin.last w) ∉ descents p := by
  rw [mem_descents_iff]
  rintro ⟨i, _, hpeq⟩
  exact Fin.castSucc_ne_last i (p.injective hpeq)

private lemma first_iff_subset {w : ℕ} (S : Finset (Fin (w + 1))) (p : Tour w) :
    First S p ↔ descents p ⊆ S := by
  constructor
  · intro h x hx
    obtain ⟨i, hlt, rfl⟩ := (mem_descents_iff p x).mp hx
    exact h i hlt
  · intro h i hlt
    exact h ((mem_descents_iff p (p i.castSucc)).mpr ⟨i, hlt, rfl⟩)

private lemma second_iff_eq {w : ℕ} (B : Finset (Fin (w + 1))) (p : Tour w) :
    Second B p ↔ descents p = B := by
  constructor
  · rintro ⟨hlast, hiff⟩
    ext x
    constructor
    · intro hx
      obtain ⟨i, hlt, rfl⟩ := (mem_descents_iff p x).mp hx
      exact (hiff i).mp hlt
    · intro hx
      have hjne : p.symm x ≠ Fin.last w := by
        intro heq
        have : p (Fin.last w) = x := by rw [← heq, Equiv.apply_symm_apply]
        exact hlast (this ▸ hx)
      obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hjne
      have hpi : p i.castSucc = x := by rw [hi, Equiv.apply_symm_apply]
      rw [mem_descents_iff]
      exact ⟨i, (hiff i).mpr (hpi ▸ hx), hpi⟩
  · intro heq
    refine ⟨?_, ?_⟩
    · rw [← heq]
      exact last_not_mem_descents p
    · intro i
      rw [← heq, mem_descents_iff]
      constructor
      · intro hlt
        exact ⟨i, hlt, rfl⟩
      · rintro ⟨j, hlt, hpeq⟩
        have hji : j = i := Fin.castSucc_injective w (p.injective hpeq)
        exact hji ▸ hlt

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (C : Finset α) :
    ∑ T ∈ C.powerset, (-1 : ℤ) ^ T.card = if C = ∅ then 1 else 0 := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [if_neg (Finset.insert_ne_empty a s), Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hneg : ∀ T ∈ s.powerset, (-1 : ℤ) ^ (insert a T).card = -((-1 : ℤ) ^ T.card) := by
          intro T hT
          have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
          rw [Finset.card_insert_of_notMem haT, pow_succ, mul_neg_one]
        rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib, add_neg_cancel]
      · intro T₁ hT₁ T₂ hT₂ heq
        have ha₁ : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
        have ha₂ : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
        have := congrArg (fun u => u.erase a) heq
        simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
    · rw [Finset.disjoint_left]
      intro T hTs hTim
      obtain ⟨T', _, rfl⟩ := Finset.mem_image.mp hTim
      exact ha (Finset.mem_powerset.mp hTs (Finset.mem_insert_self a T'))

private lemma inner_alternating_sum {α : Type*} [DecidableEq α] (B D : Finset α) :
    ∑ S ∈ B.powerset, (if D ⊆ S then (-1 : ℤ) ^ (B.card - S.card) else 0) =
      if D = B then 1 else 0 := by
  by_cases hsub : D ⊆ B
  · rw [← Finset.sum_filter]
    have hbij : ∑ S ∈ B.powerset.filter (fun S => D ⊆ S), (-1 : ℤ) ^ (B.card - S.card) =
        ∑ T ∈ (B \ D).powerset, (-1 : ℤ) ^ T.card := by
      refine Finset.sum_bij (fun S _ => B \ S) ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff Subset.rfl hS.2
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
        have := congrArg (fun u => B \ u) heq
        simpa [Finset.sdiff_sdiff_eq_self hS₁.1, Finset.sdiff_sdiff_eq_self hS₂.1] using this
      · intro T hT
        rw [Finset.mem_powerset] at hT
        have hTB : T ⊆ B := Subset.trans hT Finset.sdiff_subset
        refine ⟨B \ T, ?_, Finset.sdiff_sdiff_eq_self hTB⟩
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.sdiff_subset, ?_⟩
        intro x hx
        rw [Finset.mem_sdiff]
        exact ⟨hsub hx, fun hxT => (Finset.mem_sdiff.mp (hT hxT)).2 hx⟩
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS.1]
    rw [hbij, sum_powerset_neg_one_pow]
    have hempty : B \ D = ∅ ↔ D = B := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Subset.antisymm hsub h, fun h => h ▸ Subset.rfl⟩
    by_cases hDB : D = B
    · rw [if_pos (hempty.mpr hDB), if_pos hDB]
    · rw [if_neg (fun h => hDB (hempty.mp h)), if_neg hDB]
  · have hne : D ≠ B := fun h => hsub (h ▸ Subset.rfl)
    rw [if_neg hne]
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [if_neg]
    intro hDS
    exact hsub (Subset.trans hDS (Finset.mem_powerset.mp hS))

end OMA_mo_408765

theorem OMA.solution : type_of% @OMA.S_mo_408765.main := by
  classical
  intro w B
  constructor
  · intro p
    rw [OMA_mo_408765.second_iff_eq]
    constructor
    · intro hDB
      refine ⟨B, ⟨Finset.Subset.rfl, (OMA_mo_408765.first_iff_subset B p).mpr hDB.le⟩, ?_⟩
      rintro S ⟨hSB, hFS⟩
      exact Finset.Subset.antisymm hSB (hDB ▸ (OMA_mo_408765.first_iff_subset S p).mp hFS)
    · rintro ⟨S, ⟨hSB, hFS⟩, huniq⟩
      have hDS : OMA_mo_408765.descents p ⊆ S := (OMA_mo_408765.first_iff_subset S p).mp hFS
      have hDB : OMA_mo_408765.descents p ⊆ B := Finset.Subset.trans hDS hSB
      have h1 : OMA_mo_408765.descents p = S :=
        huniq _ ⟨hDB, (OMA_mo_408765.first_iff_subset _ p).mpr Finset.Subset.rfl⟩
      have h2 : B = S :=
        huniq _ ⟨Finset.Subset.rfl, (OMA_mo_408765.first_iff_subset B p).mpr hDB⟩
      exact h1.trans h2.symm
  · have hcard_second : (Nat.card {p : OMA.S_mo_408765.Tour w // OMA.S_mo_408765.Second B p} : ℤ) =
        ∑ p : OMA.S_mo_408765.Tour w, if OMA_mo_408765.descents p = B then (1 : ℤ) else 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun p : OMA.S_mo_408765.Tour w => OMA.S_mo_408765.Second B p) =
          Finset.univ.filter fun p : OMA.S_mo_408765.Tour w => OMA_mo_408765.descents p = B := by
        ext p; simp [OMA_mo_408765.second_iff_eq]
      rw [hfilt, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    have hcard_first : ∀ S : Finset (Fin (w + 1)), OMA.S_mo_408765.firstCount S =
        ∑ p : OMA.S_mo_408765.Tour w, if OMA_mo_408765.descents p ⊆ S then (1 : ℤ) else 0 := by
      intro S
      rw [OMA.S_mo_408765.firstCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun p : OMA.S_mo_408765.Tour w => OMA.S_mo_408765.First S p) =
          Finset.univ.filter fun p : OMA.S_mo_408765.Tour w => OMA_mo_408765.descents p ⊆ S := by
        ext p; simp [OMA_mo_408765.first_iff_subset]
      rw [hfilt, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    rw [hcard_second]
    simp_rw [hcard_first, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← OMA_mo_408765.inner_alternating_sum B (OMA_mo_408765.descents p)]
    refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
