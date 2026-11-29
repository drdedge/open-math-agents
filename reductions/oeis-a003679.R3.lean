import OMAStatements.S_oeis_a003679

/-! The census is @BulletproofXXII's kernel-checked bit mask (PR #114127).
The new classes use integral orthogonal matrices with scale 25, 33, 41,
43, 45 and 49, together with a parametric Pythagorean family and
a binary norm family that also reaches squarefree values of 8n+1.
Here q(t) is the hypotenuse of the Pythagorean triple given by
u = 42t+2 and v = 18t+1. The H3 matrices have scale q(t)².
The two binary criteria in H4 each give a representation with two equal
pentagonal indices. The previously covered multiplier 81 is retained.
-/
namespace OMA.R_oeis_a003679_R3
open OMA.S_oeis_a003679
private theorem pent_mono : Monotone pent := by
  intro x y h
  unfold pent
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right (Nat.mul_le_mul_left 3 h) 1))

private def addShifted (offsets : List ℕ) (mask : ℕ) : ℕ :=
  offsets.foldr (fun p acc => (mask <<< p) ||| acc) 0

private theorem testBit_addShifted (offsets : List ℕ) (mask n : ℕ) :
    (addShifted offsets mask).testBit n = true ↔
      ∃ p ∈ offsets, p ≤ n ∧ mask.testBit (n - p) = true := by
  induction offsets with
  | nil => simp [addShifted]
  | cons p ps ih =>
    change ((mask <<< p) ||| addShifted ps mask).testBit n = true ↔ _
    rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true_iff, decide_eq_true_eq, ih]
    simp only [List.mem_cons]
    constructor
    · rintro (hp | ⟨q, hq, hle, hbit⟩)
      · exact ⟨p, Or.inl rfl, hp⟩
      · exact ⟨q, Or.inr hq, hle, hbit⟩
    · rintro ⟨q, rfl | hq, hle, hbit⟩
      · exact Or.inl ⟨hle, hbit⟩
      · exact Or.inr ⟨q, hq, hle, hbit⟩

private def pentagonals : List ℕ := (List.range 149).map pent

private def mask3 : ℕ := addShifted pentagonals (addShifted pentagonals (addShifted pentagonals 1))

private theorem testBit_mask3 {n : ℕ} (hn : n ≤ 33066) :
    mask3.testBit n = true ↔ ∃ a b c : ℕ, n = pent a + pent b + pent c := by
  simp only [mask3, testBit_addShifted, pentagonals, List.mem_map, List.mem_range,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, h₁, _, ⟨b, hb, rfl⟩, h₂, _, ⟨c, hc, rfl⟩, h₃, h₄⟩
    exact ⟨a, b, c, by omega⟩
  · rintro ⟨a, b, c, habc⟩
    have boundary : pent 149 = 33227 := by decide
    have indexBound {t : ℕ} (ht : pent t ≤ n) : t < 149 := by
      by_contra! hb
      have := pent_mono hb
      omega
    exact ⟨pent a, ⟨a, indexBound (by omega), rfl⟩, by omega,
      pent b, ⟨b, indexBound (by omega), rfl⟩, by omega,
      pent c, ⟨c, indexBound (by omega), rfl⟩, by omega, by omega⟩

private def exceptions : List ℕ := [
  4, 8, 9, 16, 19, 20, 21, 26, 30, 31, 33, 38, 42, 43, 50, 54, 55, 60, 65, 67,
  77, 81, 84, 88, 89, 90, 96, 99, 100, 101, 111, 112, 113, 120, 125, 131, 135,
  138, 142, 154, 159, 160, 166, 170, 171, 183, 195, 204, 205, 207, 217, 224,
  225, 226, 229, 230, 236, 240, 241, 243, 255, 265, 275, 277, 286, 306, 308,
  345, 346, 348, 359, 371, 375, 383, 395, 396, 402, 417, 418, 429, 436, 440,
  441, 450, 453, 486, 491, 520, 523, 525, 536, 551, 558, 561, 573, 597, 615,
  619, 631, 643, 648, 655, 680, 681, 690, 696, 701, 761, 810, 840, 843, 846,
  890, 894, 905, 906, 951, 975, 985, 987, 1056, 1059, 1095, 1110, 1125, 1165,
  1200, 1222, 1251, 1265, 1321, 1381, 1395, 1413, 1416, 1425, 1441, 1463,
  1536, 1551, 1563, 1600, 1621, 1676, 1686, 1698, 1737, 1749, 1771, 1776,
  1836, 1840, 1866, 1911, 1935, 1975, 2025, 2033, 2073, 2126, 2130, 2221,
  2310, 2361, 2398, 2448, 2487, 2505, 2580, 2706, 2736, 2841, 2861, 2910,
  2985, 2991, 3010, 3171, 3201, 3210, 3480, 3618, 3801, 3831, 3861, 3948,
  4061, 4191, 4300, 4380, 4601, 4776, 4876, 5118, 5341, 5346, 5715, 5829,
  6075, 6096, 6225, 6430, 6600, 8055, 8691, 10911, 15216, 18750, 20250, 33066]

private def exceptionMask : ℕ := addShifted exceptions 1

private theorem testBit_exceptionMask (n : ℕ) :
    exceptionMask.testBit n = true ↔ n ∈ exceptions := by
  simp only [exceptionMask, testBit_addShifted, Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro ⟨p, hp, hle, heq⟩
    exact (show p = n by omega) ▸ hp
  · intro hn
    exact ⟨n, hn, le_rfl, Nat.sub_self n⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem mask_certificate :
    mask3 % 2 ^ 33067 = ((2 ^ 33067 - 1) ^^^ exceptionMask) := by
  decide +kernel

private theorem exceptional_iff {n : ℕ} (hn : n ≤ 33066) : n ∈ NotSum3 ↔ n ∈ exceptions := by
  have hb := congrArg (fun mask => mask.testBit n) mask_certificate
  have hlt : n < 33067 := by omega
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    hlt, decide_true, Bool.true_and] at hb
  change (¬ ∃ a b c : ℕ, n = pent a + pent b + pent c) ↔ n ∈ exceptions
  rw [← testBit_mask3 hn, ← testBit_exceptionMask n, hb]
  cases exceptionMask.testBit n <;> decide

set_option maxRecDepth 12000 in
private theorem exceptions_bounded : ∀ n ∈ exceptions, n ≤ 33066 := by decide +kernel

private theorem exceptions_as_set :
    {n : ℕ | n ≤ 33066 ∧ n ∈ NotSum3} = (exceptions.toFinset : Set ℕ) := by
  ext n
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
  exact ⟨fun ⟨hle, hn⟩ => (exceptional_iff hle).mp hn,
    fun hn => ⟨exceptions_bounded n hn, (exceptional_iff (exceptions_bounded n hn)).mpr hn⟩⟩

set_option maxRecDepth 12000 in
private theorem bounded_count : {n : ℕ | n ≤ 33066 ∧ n ∈ NotSum3}.ncard = 210 := by
  rw [exceptions_as_set, Set.ncard_coe_finset]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem last_witness : 33066 ∈ NotSum3 :=
  (exceptional_iff (by decide : 33066 ≤ 33066)).mpr (by decide +kernel)


private def q (t : ℕ) : ℕ := 2088*t^2+204*t+5

private def binaryCriterion (n a b : ℕ) : Prop :=
  (8*n+1 = 969*(a^2+2*b^2) ∧ ¬3 ∣ a^2+2*b^2) ∨
    (8*n+1 = a^2+2*b^2 ∧ Even b ∧
      (((a:ℤ)+b)%6 = 5 ∧ 2*b ≤ a ∨ ((a:ℤ)-b)%6 = 5 ∧ b ≤ a))

def H1 : Prop := ∀ d ∈ ([25,33,41,43,45,49,81] : List ℕ), ∀ m : ℕ,
  ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ d^2*m+(d^2-1)/8 = pent a+pent b+pent c

def H2 : Prop := ∀ n : ℕ, 33066 < n →
  (∀ d ∈ ([25,33,41,43,45,49,81] : List ℕ), n % d^2 ≠ (d^2-1)/8) →
  (∀ t : ℕ, n % (2088*t^2+204*t+5)^4 ≠ ((2088*t^2+204*t+5)^4-1)/8) →
  (∀ a b : ℕ, ¬((8*n+1 = 969*(a^2+2*b^2) ∧ ¬3 ∣ a^2+2*b^2) ∨
    (8*n+1 = a^2+2*b^2 ∧ Even b ∧
      (((a:ℤ)+b)%6 = 5 ∧ 2*b ≤ a ∨ ((a:ℤ)-b)%6 = 5 ∧ b ≤ a)))) →
  ∃ a b c : ℕ, n = pent a+pent b+pent c

def H3 : Prop := ∀ t m : ℕ, ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
  (2088*t^2+204*t+5)^4*m+((2088*t^2+204*t+5)^4-1)/8 = pent a+pent b+pent c

def H4 : Prop := ∀ n a b : ℕ,
  ((8*n+1 = 969*(a^2+2*b^2) ∧ ¬3 ∣ a^2+2*b^2) ∨
    (8*n+1 = a^2+2*b^2 ∧ Even b ∧
      (((a:ℤ)+b)%6 = 5 ∧ 2*b ≤ a ∨ ((a:ℤ)-b)%6 = 5 ∧ b ≤ a))) →
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = pent x+pent x+pent y

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a003679.main := by
  intro hclass hl hparam hbinary
  have upper : ∀ n ∈ NotSum3, n ≤ 33066 := by
    intro n hn
    by_contra! hgt
    by_cases hc : ∀ d ∈ ([25,33,41,43,45,49,81] : List ℕ), n % d^2 ≠ (d^2-1)/8
    · by_cases hp : ∀ t : ℕ, n % (q t)^4 ≠ ((q t)^4-1)/8
      · by_cases hb : ∀ a b : ℕ, ¬binaryCriterion n a b
        · exact hn (hl n hgt hc hp hb)
        · push Not at hb
          obtain ⟨a,b,hb⟩ := hb
          obtain ⟨x,y,_,_,hxy⟩ := hbinary n a b hb
          exact hn ⟨x,x,y,hxy⟩
      · push Not at hp
        obtain ⟨t,ht⟩ := hp
        obtain ⟨a,b,c,_,_,_,hs⟩ := hparam t (n/(q t)^4)
        have h := Nat.mod_add_div n ((q t)^4)
        rw [ht, Nat.add_comm] at h
        exact hn ⟨a,b,c,h.symm.trans hs⟩
    · push Not at hc
      obtain ⟨d,hd,hr⟩ := hc
      obtain ⟨a,b,c,_,_,_,hs⟩ := hclass d hd (n/d^2)
      have h := Nat.mod_add_div n (d^2)
      rw [hr, Nat.add_comm] at h
      exact hn ⟨a,b,c,h.symm.trans hs⟩
  have hset : NotSum3 = {n : ℕ | n ≤ 33066 ∧ n ∈ NotSum3} := by
    ext n
    exact ⟨fun h => ⟨upper n h, h⟩, And.right⟩
  have hfinite : NotSum3.Finite := (Finset.range 33067).finite_toSet.subset (fun n hn =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (upper n hn)))
  exact ⟨hset ▸ bounded_count, hfinite, last_witness, upper⟩

end OMA.R_oeis_a003679_R3
