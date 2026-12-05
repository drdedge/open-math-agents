import OMAStatements.S_mo_512584
import Mathlib

open CategoryTheory

namespace Aux512584

open OMA.S_mo_512584

abbrev A := Fin 2

/-- `0` is an isolated point; the positive numbers form a chain. -/
structure Cc : Type where
  v : ℕ

instance : Preorder Cc where
  le x y := x.v = y.v ∨ (0 < x.v ∧ x.v < y.v)
  le_refl x := Or.inl rfl
  le_trans x y z h1 h2 := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · left; omega
    · right; omega
    · right; omega
    · right; omega

lemma le_def' (x y : Cc) : x ≤ y ↔ (x.v = y.v ∨ (0 < x.v ∧ x.v < y.v)) := Iff.rfl

def Q (x : Cc) : Cc := ⟨if x.v = 0 then 0 else x.v + 1⟩

def Fo : A × Cc → Cc := fun p => if p.1 = 0 then p.2 else Q p.2

lemma Q_mono {c d : Cc} (h : c ≤ d) : Q c ≤ Q d := by
  rw [le_def'] at *
  simp only [Q]
  split_ifs <;> omega

lemma le_Q (c : Cc) : c ≤ Q c := by
  rw [le_def']
  simp only [Q]
  split_ifs <;> omega

lemma Fo_mono {p q : A × Cc} (h1 : p.1 ≤ q.1) (h2 : p.2 ≤ q.2) : Fo p ≤ Fo q := by
  unfold Fo
  by_cases hp : p.1 = 0 <;> by_cases hq : q.1 = 0
  · rw [if_pos hp, if_pos hq]; exact h2
  · rw [if_pos hp, if_neg hq]; exact h2.trans (le_Q _)
  · exfalso
    rw [hq] at h1
    exact hp (le_antisymm h1 (Fin.zero_le _))
  · rw [if_neg hp, if_neg hq]; exact Q_mono h2

def mkF {A C : Type} [SmallCategory A] [SmallCategory C] [∀ x y : C, Subsingleton (x ⟶ y)]
    (o : A × C → C) (m : ∀ {p q : A × C}, (p.1 ⟶ q.1) → (p.2 ⟶ q.2) → (o p ⟶ o q)) :
    A × C ⥤ C where
  obj := o
  map f := m f.1 f.2
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def F := mkF (A := A) (C := Cc) Fo (fun f g => homOfLE (Fo_mono (leOfHom f) (leOfHom g)))

lemma Fo_top (a : A) : Fo (a, ⟨0⟩) ≤ (⟨0⟩ : Cc) := by
  unfold Fo
  split_ifs
  · exact le_refl _
  · exact le_of_eq rfl

def Mm : Endofunctor.Algebra (globalEndofunctor F) where
  a := (Functor.const A).obj (⟨0⟩ : Cc)
  str :=
    { app := fun a => homOfLE (Fo_top a)
      naturality := fun _ _ _ => Subsingleton.elim _ _ }

lemma obj_eq (N : Endofunctor.Algebra (globalEndofunctor F)) (a : A) :
    N.a.obj a = (⟨0⟩ : Cc) := by
  have h1 : Fo (1, N.a.obj 1) ≤ N.a.obj 1 := leOfHom (N.str.app 1)
  have e : Fo ((1 : A), N.a.obj 1) = Q (N.a.obj 1) := if_neg (show ¬ ((1 : A) = 0) by decide)
  rw [e] at h1
  have h2 : (N.a.obj 1).v = 0 := by
    rw [le_def'] at h1
    simp only [Q] at h1
    split_ifs at h1 <;> omega
  have ha : a ≤ (1 : A) := by fin_cases a <;> decide
  have h3 : N.a.obj a ≤ N.a.obj 1 := leOfHom (N.a.map (homOfLE ha))
  rw [le_def'] at h3
  have key : ∀ x : Cc, x.v = 0 → x = ⟨0⟩ := by
    rintro ⟨v⟩ hv
    cases hv
    rfl
  apply key
  omega

def isInit : Limits.IsInitial Mm :=
  Limits.IsInitial.ofUniqueHom
    (fun N =>
      { f :=
          { app := fun a => homOfLE (by
              show (⟨0⟩ : Cc) ≤ N.a.obj a
              rw [obj_eq N a])
            naturality := fun _ _ _ => Subsingleton.elim _ _ }
        h := by
          apply NatTrans.ext
          funext a
          exact Subsingleton.elim _ _ })
    (fun N m => by
      apply Endofunctor.Algebra.Hom.ext
      apply NatTrans.ext
      funext a
      exact Subsingleton.elim _ _)

end Aux512584

open Aux512584 OMA.S_mo_512584 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512584.main) := by
  intro h
  have h1 := (h A Cc F Mm).1 ⟨isInit⟩ 0
  obtain ⟨hI⟩ := h1
  have e0 : Fo ((0 : A), (⟨1⟩ : Cc)) ≤ (⟨1⟩ : Cc) := by
    rw [show Fo ((0 : A), (⟨1⟩ : Cc)) = ⟨1⟩ from if_pos rfl]
  let X : Endofunctor.Algebra (pointwiseEndofunctor F (0 : A)) :=
    { a := (⟨1⟩ : Cc), str := homOfLE e0 }
  have h2 : (⟨0⟩ : Cc) ≤ ⟨1⟩ := leOfHom (hI.to X).f
  rw [le_def'] at h2
  simp at h2
