import OMAStatements.S_mo_229246

open OMA.S_mo_229246

private structure HO where
  val : Fin 15
deriving DecidableEq

private def hoRk (x : HO) : ℤ :=
  if x.val.val = 0 then -1
  else if x.val.val ≤ 3 then 0
  else if x.val.val ≤ 9 then 1
  else if x.val.val ≤ 13 then 2
  else 3

private def hoLeBool (x y : Fin 15) : Bool :=
  x == y || x.val == 0 || y.val == 14 ||
  (1 <= x.val && x.val <= 3 && 10 <= y.val && y.val <= 13) ||
  (x.val == 1 && (y.val == 4 || y.val == 5 || y.val == 6 || y.val == 7)) ||
  (x.val == 2 && (y.val == 4 || y.val == 5 || y.val == 8 || y.val == 9)) ||
  (x.val == 3 && (y.val == 6 || y.val == 7 || y.val == 8 || y.val == 9)) ||
  (y.val == 10 && (x.val == 4 || x.val == 6 || x.val == 8)) ||
  (y.val == 11 && (x.val == 4 || x.val == 7 || x.val == 9)) ||
  (y.val == 12 && (x.val == 5 || x.val == 6 || x.val == 9)) ||
  (y.val == 13 && (x.val == 5 || x.val == 7 || x.val == 8))

private def hoLtBool (x y : Fin 15) : Bool :=
  hoLeBool x y && !hoLeBool y x

private lemma hoLeBool_refl : ∀ x : Fin 15, hoLeBool x x = true := by decide
private lemma hoLeBool_trans : ∀ x y z : Fin 15, hoLeBool x y = true → hoLeBool y z = true → hoLeBool x z = true := by decide
private lemma hoLeBool_antisymm : ∀ x y : Fin 15, hoLeBool x y = true → hoLeBool y x = true → x = y := by decide

private instance : PartialOrder HO where
  le x y := hoLeBool x.val y.val = true
  lt x y := hoLtBool x.val y.val = true
  le_refl x := hoLeBool_refl x.val
  le_trans x y z h1 h2 := hoLeBool_trans x.val y.val z.val h1 h2
  le_antisymm x y h1 h2 := by
    cases x; cases y
    exact congrArg HO.mk (hoLeBool_antisymm _ _ h1 h2)
  lt_iff_le_not_ge x y := by
    change hoLtBool x.val y.val = true ↔ hoLeBool x.val y.val = true ∧ ¬ hoLeBool y.val x.val = true
    simp [hoLtBool]

private def hoStep (F G X Y : Fin 15) : Bool :=
  hoLtBool F Y && hoLtBool Y G && (hoLeBool X Y || hoLeBool Y X)

private def hoGrow (F G : Fin 15) (S : List (Fin 15)) : List (Fin 15) :=
  (List.finRange 15).filter (fun Y => S.any (fun X => X == Y || hoStep F G X Y))

private def hoReachSet (F G : Fin 15) : ℕ → Fin 15 → List (Fin 15)
  | 0, A => [A]
  | k + 1, A => hoGrow F G (hoReachSet F G k A)

private lemma hoReachSet_sound (F G A : Fin 15) :
    ∀ k B, B ∈ hoReachSet F G k A →
      Relation.ReflTransGen (fun X Y : HO => (⟨F⟩ : HO) < Y ∧ Y < ⟨G⟩ ∧ (X ≤ Y ∨ Y ≤ X)) ⟨A⟩ ⟨B⟩ := by
  intro k
  induction k with
  | zero =>
    intro B hB
    simp only [hoReachSet, List.mem_singleton] at hB
    rw [hB]
  | succ k ih =>
    intro B hB
    simp only [hoReachSet, hoGrow, List.mem_filter, List.any_eq_true, Bool.or_eq_true,
      beq_iff_eq] at hB
    rcases hB.2 with ⟨X, hXS, rfl | hstep⟩
    · exact ih X hXS
    · refine Relation.ReflTransGen.tail (ih X hXS) ?_
      simp only [hoStep, Bool.and_eq_true, Bool.or_eq_true] at hstep
      exact ⟨hstep.1.1, hstep.1.2, hstep.2⟩

private lemma ho_strictMono_dec : ∀ x y : Fin 15, hoLtBool x y = true → hoRk ⟨x⟩ < hoRk ⟨y⟩ := by decide
private lemma ho_least_dec : ∀ x : Fin 15, hoLeBool 0 x = true := by decide
private lemma ho_greatest_dec : ∀ x : Fin 15, hoLeBool x 14 = true := by decide
private lemma ho_no_gap_dec : ∀ F G : Fin 15, hoLtBool F G = true → hoRk ⟨F⟩ + 1 < hoRk ⟨G⟩ →
    ∃ H : Fin 15, hoLtBool F H = true ∧ hoLtBool H G = true := by decide
private lemma ho_diamond_dec : ∀ F G : Fin 15, hoLtBool F G = true → hoRk ⟨G⟩ = hoRk ⟨F⟩ + 2 →
    ∃ A B : Fin 15, A ≠ B ∧ ∀ H : Fin 15, (hoLtBool F H = true ∧ hoLtBool H G = true) ↔ (H = A ∨ H = B) := by decide
private lemma ho_strongly_connected_dec :
    ∀ F G A B : Fin 15,
      hoLtBool F G = true → hoRk ⟨F⟩ + 3 ≤ hoRk ⟨G⟩ →
      hoLtBool F A = true → hoLtBool A G = true → hoLtBool F B = true → hoLtBool B G = true →
      (hoReachSet F G 6 A).contains B = true := by
  decide +kernel

private lemma ho_isPolytope : IsAbstractPolytope 3 hoRk := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨F⟩ ⟨G⟩ h; exact ho_strictMono_dec F G h
  · exact ⟨⟨0⟩, rfl, fun ⟨x⟩ => ho_least_dec x⟩
  · exact ⟨⟨14⟩, rfl, fun ⟨x⟩ => ho_greatest_dec x⟩
  · rintro ⟨F⟩ ⟨G⟩ h1 h2
    obtain ⟨H, hFH, hHG⟩ := ho_no_gap_dec F G h1 h2
    exact ⟨⟨H⟩, hFH, hHG⟩
  · rintro ⟨F⟩ ⟨G⟩ h1 h2
    obtain ⟨A, B, hne, hall⟩ := ho_diamond_dec F G h1 h2
    refine ⟨⟨A⟩, ⟨B⟩, fun h => hne (congrArg HO.val h), fun ⟨H⟩ => ?_⟩
    exact (hall H).trans (by simp [HO.mk.injEq])
  · rintro ⟨F⟩ ⟨G⟩ hFG hgap ⟨A⟩ ⟨B⟩ hFA hAG hFB hBG
    have hmem : B ∈ hoReachSet F G 6 A :=
      List.elem_iff.mp (ho_strongly_connected_dec F G A B hFG hgap hFA hAG hFB hBG)
    exact hoReachSet_sound F G A 6 B hmem

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229246.main) := by
  intro hmain
  obtain ⟨r, s, hs0, hsr, _, _, hodd⟩ :=
    hmain HO 3 hoRk ho_isPolytope (by omega) 0 (by omega) (by omega)
      ⟨1⟩ ⟨2⟩ ⟨3⟩ rfl rfl rfl (by decide) (by decide)
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, hs0] at hsr
    exact absurd hsr (by decide)
  obtain ⟨hrk1, hnotle⟩ := hodd 1 hr_pos (by decide)
  have hrk1' : hoRk ⟨(s 1).val⟩ = 2 := by
    change hoRk (s 1) = 2
    omega
  have hall : ∀ f : Fin 15, hoRk ⟨f⟩ = 2 → hoLeBool 3 f = true := by decide
  exact hnotle (hall (s 1).val hrk1')
