import OMAStatements.S_mo_118417
import Mathlib.GroupTheory.GroupAction.Quotient

open OMA.S_mo_118417
open scoped Matrix

private abbrev SL4 := Matrix.SpecialLinearGroup (Fin 4) (ZMod 2)

private def bitZ (w k : ℕ) : ZMod 2 :=
  if (w >>> k) &&& 1 == 1 then 1 else 0

private def skewMat (w : Fin 64) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![0, bitZ w.1 0, bitZ w.1 1, bitZ w.1 2;
     bitZ w.1 0, 0, bitZ w.1 3, bitZ w.1 4;
     bitZ w.1 1, bitZ w.1 3, 0, bitZ w.1 5;
     bitZ w.1 2, bitZ w.1 4, bitZ w.1 5, 0]

private def packMat (A : Matrix (Fin 4) (Fin 4) (ZMod 2)) : Fin 64 :=
  ⟨(A 0 1).val + 2 * (A 0 2).val + 4 * (A 0 3).val +
   8 * (A 1 2).val + 16 * (A 1 3).val + 32 * (A 2 3).val, by
    have h01 : (A 0 1).val < 2 := ZMod.val_lt (A 0 1)
    have h02 : (A 0 2).val < 2 := ZMod.val_lt (A 0 2)
    have h03 : (A 0 3).val < 2 := ZMod.val_lt (A 0 3)
    have h12 : (A 1 2).val < 2 := ZMod.val_lt (A 1 2)
    have h13 : (A 1 3).val < 2 := ZMod.val_lt (A 1 3)
    have h23 : (A 2 3).val < 2 := ZMod.val_lt (A 2 3)
    omega⟩

private def IsAlt (A : Matrix (Fin 4) (Fin 4) (ZMod 2)) : Prop :=
  (∀ i, A i i = 0) ∧ (∀ i j, A i j = A j i)

private lemma packMat_skewMat (w : Fin 64) : packMat (skewMat w) = w := by
  revert w; decide +kernel

private lemma isAlt_skewMat (w : Fin 64) : IsAlt (skewMat w) := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl

private lemma bitZ_pack (a0 a1 a2 a3 a4 a5 : ZMod 2) :
    let n := a0.val + 2 * a1.val + 4 * a2.val + 8 * a3.val + 16 * a4.val + 32 * a5.val
    bitZ n 0 = a0 ∧ bitZ n 1 = a1 ∧ bitZ n 2 = a2 ∧
    bitZ n 3 = a3 ∧ bitZ n 4 = a4 ∧ bitZ n 5 = a5 := by
  revert a0 a1 a2 a3 a4 a5; decide +kernel

private lemma skewMat_packMat {A : Matrix (Fin 4) (Fin 4) (ZMod 2)} (hA : IsAlt A) :
    skewMat (packMat A) = A := by
  have hb := bitZ_pack (A 0 1) (A 0 2) (A 0 3) (A 1 2) (A 1 3) (A 2 3)
  ext i j
  fin_cases i <;> fin_cases j
  · exact (hA.1 0).symm
  · exact hb.1
  · exact hb.2.1
  · exact hb.2.2.1
  · exact hb.1.trans (hA.2 0 1)
  · exact (hA.1 1).symm
  · exact hb.2.2.2.1
  · exact hb.2.2.2.2.1
  · exact hb.2.1.trans (hA.2 0 2)
  · exact hb.2.2.2.1.trans (hA.2 1 2)
  · exact (hA.1 2).symm
  · exact hb.2.2.2.2.2
  · exact hb.2.2.1.trans (hA.2 0 3)
  · exact hb.2.2.2.2.1.trans (hA.2 1 3)
  · exact hb.2.2.2.2.2.trans (hA.2 2 3)
  · exact (hA.1 3).symm

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma isAlt_conj (g : Matrix (Fin 4) (Fin 4) (ZMod 2))
    {A : Matrix (Fin 4) (Fin 4) (ZMod 2)} (hA : IsAlt A) :
    IsAlt (g * A * gᵀ) := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    have h00 := hA.1 0; have h11 := hA.1 1; have h22 := hA.1 2; have h33 := hA.1 3
    have h10 := hA.2 1 0; have h20 := hA.2 2 0; have h30 := hA.2 3 0
    have h21 := hA.2 2 1; have h31 := hA.2 3 1; have h32 := hA.2 3 2
    rw [h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
    have hring :
        (g i 0 * 0 + g i 1 * A 0 1 + g i 2 * A 0 2 + g i 3 * A 0 3) * g i 0 +
        (g i 0 * A 0 1 + g i 1 * 0 + g i 2 * A 1 2 + g i 3 * A 1 3) * g i 1 +
        (g i 0 * A 0 2 + g i 1 * A 1 2 + g i 2 * 0 + g i 3 * A 2 3) * g i 2 +
        (g i 0 * A 0 3 + g i 1 * A 1 3 + g i 2 * A 2 3 + g i 3 * 0) * g i 3 =
        (g i 0 * g i 1 * A 0 1 + g i 0 * g i 1 * A 0 1) +
        (g i 0 * g i 2 * A 0 2 + g i 0 * g i 2 * A 0 2) +
        (g i 0 * g i 3 * A 0 3 + g i 0 * g i 3 * A 0 3) +
        (g i 1 * g i 2 * A 1 2 + g i 1 * g i 2 * A 1 2) +
        (g i 1 * g i 3 * A 1 3 + g i 1 * g i 3 * A 1 3) +
        (g i 2 * g i 3 * A 2 3 + g i 2 * g i 3 * A 2 3) := by ring
    rw [hring]
    simp only [zmod2_add_self, add_zero]
  · have hAt : Aᵀ = A := by ext a b; exact (hA.2 a b).symm
    have ht : (g * A * gᵀ)ᵀ = g * A * gᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hAt, Matrix.mul_assoc]
    exact congrFun (congrFun ht j) i

private def actW (g : SL4) (w : Fin 64) : Fin 64 :=
  packMat (g.1 * skewMat w * g.1ᵀ)

private lemma actW_one (w : Fin 64) : actW 1 w = w := by
  unfold actW
  change packMat ((1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) * skewMat w * (1 : Matrix (Fin 4) (Fin 4) (ZMod 2))ᵀ) = w
  simp [packMat_skewMat]

private lemma actW_mul (g h : SL4) (w : Fin 64) : actW (g * h) w = actW g (actW h w) := by
  unfold actW
  have h1 : skewMat (packMat (h.1 * skewMat w * h.1ᵀ)) = h.1 * skewMat w * h.1ᵀ :=
    skewMat_packMat (isAlt_conj h.1 (isAlt_skewMat w))
  rw [h1]
  congr 1
  change (g.1 * h.1) * skewMat w * (g.1 * h.1)ᵀ = g.1 * (h.1 * skewMat w * h.1ᵀ) * g.1ᵀ
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

private lemma actW_injective (g : SL4) : Function.Injective (actW g) := by
  intro w₁ w₂ h
  have h1 := congrArg (actW g⁻¹) h
  rw [← actW_mul, ← actW_mul, inv_mul_cancel, actW_one, actW_one] at h1
  exact h1

private def xor64 (x y : Fin 64) : Fin 64 :=
  ⟨x.1 ^^^ y.1, Nat.xor_lt_two_pow (n := 6) x.2 y.2⟩

private lemma skewMat_xor (x y : Fin 64) :
    skewMat (xor64 x y) = skewMat x + skewMat y := by
  have hb : ∀ k : Fin 6, bitZ (x.1 ^^^ y.1) k.1 = bitZ x.1 k.1 + bitZ y.1 k.1 := by
    intro k
    have hbit : ∀ a b : ℕ, (a ^^^ b) >>> k.1 &&& 1 = ((a >>> k.1 &&& 1) ^^^ (b >>> k.1 &&& 1)) := by
      intro a b
      rw [Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right]
    simp only [bitZ, hbit]
    have hx : x.1 >>> k.1 &&& 1 < 2 := Nat.and_lt_two_pow (x.1 >>> k.1) (show 1 < 2 ^ 1 by omega)
    have hy : y.1 >>> k.1 &&& 1 < 2 := Nat.and_lt_two_pow (y.1 >>> k.1) (show 1 < 2 ^ 1 by omega)
    set u := x.1 >>> k.1 &&& 1
    set v := y.1 >>> k.1 &&& 1
    interval_cases u <;> interval_cases v <;> decide
  ext i j
  fin_cases i <;> fin_cases j
  · simp [skewMat]
  · exact hb 0
  · exact hb 1
  · exact hb 2
  · exact hb 0
  · simp [skewMat]
  · exact hb 3
  · exact hb 4
  · exact hb 1
  · exact hb 3
  · simp [skewMat]
  · exact hb 5
  · exact hb 2
  · exact hb 4
  · exact hb 5
  · simp [skewMat]

private lemma actW_xor (g : SL4) (x y : Fin 64) :
    actW g (xor64 x y) = xor64 (actW g x) (actW g y) := by
  have hA : IsAlt (g.1 * skewMat x * g.1ᵀ) := isAlt_conj g.1 (isAlt_skewMat x)
  have hB : IsAlt (g.1 * skewMat y * g.1ᵀ) := isAlt_conj g.1 (isAlt_skewMat y)
  have hsum : g.1 * skewMat (xor64 x y) * g.1ᵀ =
      g.1 * skewMat x * g.1ᵀ + g.1 * skewMat y * g.1ᵀ := by
    rw [skewMat_xor, Matrix.mul_add, Matrix.add_mul]
  unfold actW
  rw [hsum]
  rw [← skewMat_packMat hA, ← skewMat_packMat hB, ← skewMat_xor, packMat_skewMat,
    packMat_skewMat, packMat_skewMat]

private def Q64 (w : Fin 64) : Bool :=
  let b0 := (w.1 >>> 0) &&& 1 == 1
  let b1 := (w.1 >>> 1) &&& 1 == 1
  let b2 := (w.1 >>> 2) &&& 1 == 1
  let b3 := (w.1 >>> 3) &&& 1 == 1
  let b4 := (w.1 >>> 4) &&& 1 == 1
  let b5 := (w.1 >>> 5) &&& 1 == 1
  ((b0 && b5) != (b1 && b4)) != (b2 && b3)

private def B64 (x y : Fin 64) : Bool :=
  (Q64 (xor64 x y) != Q64 x) != Q64 y

private lemma det_skewMat_eq_Q64 (w : Fin 64) :
    (skewMat w).det = if Q64 w then 1 else 0 := by
  revert w; decide +kernel

private lemma Q64_actW (g : SL4) (w : Fin 64) : Q64 (actW g w) = Q64 w := by
  have hdet : (skewMat (actW g w)).det = (skewMat w).det := by
    unfold actW
    rw [skewMat_packMat (isAlt_conj g.1 (isAlt_skewMat w))]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, g.2]
    simp
  rw [det_skewMat_eq_Q64, det_skewMat_eq_Q64] at hdet
  cases h1 : Q64 (actW g w) <;> cases h2 : Q64 w <;> simp_all

private lemma B64_actW (g : SL4) (x y : Fin 64) :
    B64 (actW g x) (actW g y) = B64 x y := by
  unfold B64
  rw [← actW_xor, Q64_actW, Q64_actW, Q64_actW]

private def IsStar (S : Finset (Fin 64)) : Prop :=
  S.card = 7 ∧ (∀ x ∈ S, Q64 x = true) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → B64 x y = true)

private def starFinset : Fin 8 → Finset (Fin 64)
  | 0 => {12, 22, 27, 39, 41, 53, 58}
  | 1 => {12, 23, 26, 37, 43, 54, 57}
  | 2 => {13, 22, 26, 35, 44, 49, 63}
  | 3 => {13, 23, 27, 33, 46, 50, 60}
  | 4 => {14, 18, 29, 39, 43, 49, 60}
  | 5 => {14, 19, 28, 37, 41, 50, 63}
  | 6 => {15, 18, 28, 35, 46, 53, 57}
  | 7 => {15, 19, 29, 33, 44, 54, 58}

private lemma starFinset_isStar (k : Fin 8) : IsStar (starFinset k) := by
  unfold IsStar
  revert k; decide +kernel

private lemma starFinset_injective : Function.Injective starFinset := by
  decide +kernel

private def common3 (x y z : Fin 64) : Finset (Fin 64) :=
  Finset.univ.filter fun w : Fin 64 =>
    Q64 w && (w == x || B64 w x) && (w == y || B64 w y) && (w == z || B64 w z)

private lemma common3_check :
    ∀ x : Fin 64, ∀ y : Fin 64, ∀ z : Fin 64,
      Q64 x = true → Q64 y = true → Q64 z = true →
      x.1 < y.1 → y.1 < z.1 →
      B64 x y = true → B64 y z = true → B64 x z = true →
      7 ≤ (common3 x y z).card →
      ∃ k : Fin 8, common3 x y z = starFinset k := by
  decide +kernel

private lemma isStar_eq_starFinset {S : Finset (Fin 64)} (hS : IsStar S) :
    ∃ k : Fin 8, S = starFinset k := by
  obtain ⟨hcard, hQ, hB⟩ := hS
  have hne0 : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' hne0
  have haS : a ∈ S := Finset.min'_mem S hne0
  have hS1_card : (S.erase a).card = 6 := by rw [Finset.card_erase_of_mem haS, hcard]
  have hne1 : (S.erase a).Nonempty := Finset.card_pos.mp (by omega)
  let b := (S.erase a).min' hne1
  have hb_er : b ∈ S.erase a := Finset.min'_mem _ hne1
  have hbS : b ∈ S := Finset.mem_of_mem_erase hb_er
  have hab_ne : b ≠ a := Finset.ne_of_mem_erase hb_er
  have hab : a.1 < b.1 := lt_of_le_of_ne (Finset.min'_le S b hbS) (fun h => hab_ne (Fin.ext h.symm))
  have hS2_card : ((S.erase a).erase b).card = 5 := by
    rw [Finset.card_erase_of_mem hb_er, hS1_card]
  have hne2 : ((S.erase a).erase b).Nonempty := Finset.card_pos.mp (by omega)
  let c := ((S.erase a).erase b).min' hne2
  have hc_er2 : c ∈ (S.erase a).erase b := Finset.min'_mem _ hne2
  have hc_er1 : c ∈ S.erase a := Finset.mem_of_mem_erase hc_er2
  have hcS : c ∈ S := Finset.mem_of_mem_erase hc_er1
  have hcb_ne : c ≠ b := Finset.ne_of_mem_erase hc_er2
  have hca_ne : c ≠ a := Finset.ne_of_mem_erase hc_er1
  have hbc : b.1 < c.1 :=
    lt_of_le_of_ne (Finset.min'_le (S.erase a) c hc_er1) (fun h => hcb_ne (Fin.ext h.symm))
  have hsub : S ⊆ common3 a b c := by
    intro w hw
    simp only [common3, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      Bool.or_eq_true, beq_iff_eq]
    refine ⟨⟨⟨hQ w hw, ?_⟩, ?_⟩, ?_⟩
    · by_cases h : w = a
      · exact Or.inl h
      · exact Or.inr (hB w hw a haS h)
    · by_cases h : w = b
      · exact Or.inl h
      · exact Or.inr (hB w hw b hbS h)
    · by_cases h : w = c
      · exact Or.inl h
      · exact Or.inr (hB w hw c hcS h)
  have hcard_com : 7 ≤ (common3 a b c).card := by
    rw [← hcard]
    exact Finset.card_le_card hsub
  obtain ⟨k, hk⟩ := common3_check a b c (hQ a haS) (hQ b hbS) (hQ c hcS) hab hbc
    (hB a haS b hbS hab_ne.symm) (hB b hbS c hcS hcb_ne.symm) (hB a haS c hcS hca_ne.symm)
    hcard_com
  refine ⟨k, ?_⟩
  rw [← hk]
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hk, (starFinset_isStar k).1, hcard])

private abbrev StarType := { S : Finset (Fin 64) // IsStar S }

private lemma actW_image_isStar (g : SL4) {S : Finset (Fin 64)} (hS : IsStar S) :
    IsStar (S.image (actW g)) := by
  obtain ⟨hcard, hQ, hB⟩ := hS
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective S (actW_injective g), hcard]
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [Q64_actW]
    exact hQ x hx
  · intro y₁ hy₁ y₂ hy₂ hne
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hy₂
    rw [B64_actW]
    exact hB x₁ hx₁ x₂ hx₂ (fun h => hne (congrArg (actW g) h))

private lemma image_actW_one (S : Finset (Fin 64)) : S.image (actW 1) = S := by
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; rwa [actW_one]
  · intro hy; exact ⟨y, hy, actW_one y⟩

private lemma image_actW_mul (S : Finset (Fin 64)) (g h : SL4) :
    (S.image (actW h)).image (actW g) = S.image (actW (g * h)) := by
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, actW_mul g h x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨actW h x, ⟨x, hx, rfl⟩, (actW_mul g h x).symm⟩

private def stabH : Subgroup SL4 where
  carrier := { g : SL4 | (starFinset 0).image (actW g) = starFinset 0 }
  one_mem' := image_actW_one (starFinset 0)
  mul_mem' := fun {a b} ha hb => by
    change (starFinset 0).image (actW (a * b)) = starFinset 0
    rw [← image_actW_mul (starFinset 0) a b, hb, ha]
  inv_mem' := fun {a} ha => by
    change (starFinset 0).image (actW a⁻¹) = starFinset 0
    have ha' : (starFinset 0).image (actW a) = starFinset 0 := ha
    calc (starFinset 0).image (actW a⁻¹)
        = ((starFinset 0).image (actW a)).image (actW a⁻¹) := by rw [ha']
      _ = (starFinset 0).image (actW (a⁻¹ * a)) := image_actW_mul (starFinset 0) a⁻¹ a
      _ = starFinset 0 := by rw [inv_mul_cancel, image_actW_one]

private def witnessMat : Fin 8 → Matrix (Fin 4) (Fin 4) (ZMod 2)
  | 0 => !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  | 1 => !![1, 1, 1, 1; 1, 0, 0, 0; 1, 1, 0, 0; 0, 0, 1, 0]
  | 2 => !![0, 0, 1, 1; 1, 0, 1, 0; 1, 1, 0, 1; 1, 1, 0, 0]
  | 3 => !![0, 0, 1, 1; 1, 1, 0, 1; 1, 0, 1, 0; 0, 0, 0, 1]
  | 4 => !![0, 0, 1, 0; 0, 1, 1, 0; 0, 1, 0, 1; 1, 0, 0, 0]
  | 5 => !![0, 1, 0, 0; 1, 0, 0, 1; 1, 0, 1, 1; 0, 0, 0, 1]
  | 6 => !![0, 0, 1, 0; 0, 0, 1, 1; 0, 1, 0, 1; 1, 1, 0, 0]
  | 7 => !![1, 0, 0, 0; 1, 0, 1, 0; 0, 1, 1, 0; 1, 1, 0, 1]

private lemma witnessMat_det (k : Fin 8) : (witnessMat k).det = 1 := by
  revert k; decide +kernel

private def witnessSL (k : Fin 8) : SL4 :=
  ⟨witnessMat k, witnessMat_det k⟩

private lemma witness_hits_star (k : Fin 8) :
    (starFinset 0).image (actW (witnessSL k)) = starFinset k := by
  revert k; decide +kernel

private noncomputable def starEquivFin8 : Fin 8 ≃ StarType :=
  Equiv.ofBijective (fun k => ⟨starFinset k, starFinset_isStar k⟩)
    ⟨fun _ _ h => starFinset_injective (congrArg Subtype.val h),
     fun S => let ⟨k, hk⟩ := isStar_eq_starFinset S.2; ⟨k, Subtype.ext hk.symm⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_118417.main := by
  refine ⟨stabH, ?_⟩
  let φ : SL4 → StarType := fun g =>
    ⟨(starFinset 0).image (actW g), actW_image_isStar g (starFinset_isStar 0)⟩
  have hrel : ∀ a b : SL4, a⁻¹ * b ∈ stabH ↔ φ a = φ b := by
    intro a b
    constructor
    · intro hab
      apply Subtype.ext
      change (starFinset 0).image (actW a) = (starFinset 0).image (actW b)
      have h1 : (starFinset 0).image (actW (a⁻¹ * b)) = starFinset 0 := hab
      calc (starFinset 0).image (actW a)
          = ((starFinset 0).image (actW (a⁻¹ * b))).image (actW a) := by rw [h1]
        _ = (starFinset 0).image (actW (a * (a⁻¹ * b))) := image_actW_mul (starFinset 0) a (a⁻¹ * b)
        _ = (starFinset 0).image (actW b) := by rw [mul_inv_cancel_left]
    · intro heq
      have hval : (starFinset 0).image (actW a) = (starFinset 0).image (actW b) :=
        congrArg Subtype.val heq
      change (starFinset 0).image (actW (a⁻¹ * b)) = starFinset 0
      calc (starFinset 0).image (actW (a⁻¹ * b))
          = ((starFinset 0).image (actW b)).image (actW a⁻¹) :=
              (image_actW_mul (starFinset 0) a⁻¹ b).symm
        _ = ((starFinset 0).image (actW a)).image (actW a⁻¹) := by rw [hval]
        _ = (starFinset 0).image (actW (a⁻¹ * a)) := image_actW_mul (starFinset 0) a⁻¹ a
        _ = starFinset 0 := by rw [inv_mul_cancel, image_actW_one]
  let f : SL4 ⧸ stabH → StarType := fun q =>
    Quotient.liftOn' q φ (fun a b h => by
      have hmem : a⁻¹ * b ∈ stabH := QuotientGroup.leftRel_apply.mp h
      exact (hrel a b).mp hmem)
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x y hxy
      refine Quotient.inductionOn₂' x y (fun a b h => ?_) hxy
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      exact (hrel a b).mpr h
    · intro S
      obtain ⟨k, hk⟩ := isStar_eq_starFinset S.2
      refine ⟨QuotientGroup.mk (witnessSL k), Subtype.ext ?_⟩
      change (starFinset 0).image (actW (witnessSL k)) = S.1
      rw [witness_hits_star k, hk]
  have e : SL4 ⧸ stabH ≃ Fin 8 := (Equiv.ofBijective f hf_bij).trans starEquivFin8.symm
  rw [Subgroup.index, Nat.card_congr e, Nat.card_fin]
