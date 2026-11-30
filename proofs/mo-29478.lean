import OMAStatements.S_mo_29478

namespace OMA.P_mo_29478

open OMA.S_mo_29478
open scoped Polynomial

private noncomputable def ζ₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 13)
private noncomputable def ζ₉ : ℂ := ζ₁ ^ 9

private lemma ζ₁_pow_13 : ζ₁ ^ 13 = 1 := by
  unfold ζ₁
  rw [← Complex.exp_nat_mul]
  have h : ((13 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 13) = 2 * Real.pi * Complex.I := by
    push_cast; field_simp
  rw [h]
  exact Complex.exp_two_pi_mul_I

private lemma ζ₉_pow_13 : ζ₉ ^ 13 = 1 := by
  unfold ζ₉
  rw [← pow_mul, mul_comm, pow_mul, ζ₁_pow_13, one_pow]

private lemma ζ₁_ne_one : ζ₁ ≠ 1 := by
  intro h
  have hre := congr_arg Complex.re h
  unfold ζ₁ at hre
  have heq : (2 * Real.pi * Complex.I / 13 : ℂ) = ((2 * Real.pi / 13 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
  have hlt : Real.cos (2 * Real.pi / 13) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by positivity)
  rw [Real.cos_zero] at hlt
  linarith

private lemma ζ₉_ne_one : ζ₉ ≠ 1 := by
  intro h
  have h3 : ζ₁ = 1 := by
    have hpow := congr_arg (fun z : ℂ => z ^ 3) h
    unfold ζ₉ at hpow
    rw [← pow_mul, one_pow] at hpow
    have h27 : ζ₁ ^ 27 = ζ₁ ^ (13 * 2 + 1) := rfl
    rw [h27, pow_add, pow_mul, ζ₁_pow_13, one_pow, one_mul, pow_one] at hpow
    exact hpow
  exact ζ₁_ne_one h3

private noncomputable def Φ₁₃ : ℚ[X] := Polynomial.cyclotomic 13 ℚ

private lemma Φ₁₃_irreducible : Irreducible Φ₁₃ :=
  Polynomial.cyclotomic.irreducible_rat (by norm_num)

private lemma aeval_Φ₁₃_eq_zero {z : ℂ} (h13 : z ^ 13 = 1) (hne : z ≠ 1) :
    Polynomial.aeval z Φ₁₃ = 0 := by
  have hsum : Φ₁₃ = ∑ i ∈ Finset.range 13, (Polynomial.X : ℚ[X]) ^ i := by
    have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    exact Polynomial.cyclotomic_prime ℚ 13
  have hval : Polynomial.aeval z Φ₁₃ = ∑ i ∈ Finset.range 13, z ^ i := by
    rw [hsum, map_sum]
    simp
  have hgeom : (∑ i ∈ Finset.range 13, z ^ i) * (z - 1) = z ^ 13 - 1 := geom_sum_mul z 13
  rw [h13, sub_self] at hgeom
  rw [hval]
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)

private lemma aeval_ζ₁_Φ₁₃ : Polynomial.aeval ζ₁ Φ₁₃ = 0 :=
  aeval_Φ₁₃_eq_zero ζ₁_pow_13 ζ₁_ne_one

private lemma aeval_ζ₉_Φ₁₃ : Polynomial.aeval ζ₉ Φ₁₃ = 0 :=
  aeval_Φ₁₃_eq_zero ζ₉_pow_13 ζ₉_ne_one

private lemma Φ₁₃_dvd_or_isCoprime (F : ℚ[X]) : Φ₁₃ ∣ F ∨ IsCoprime Φ₁₃ F := by
  let g := EuclideanDomain.gcd Φ₁₃ F
  have hg1 : g ∣ Φ₁₃ := EuclideanDomain.gcd_dvd_left Φ₁₃ F
  have hg2 : g ∣ F := EuclideanDomain.gcd_dvd_right Φ₁₃ F
  obtain ⟨k, hk⟩ := hg1
  rcases Φ₁₃_irreducible.isUnit_or_isUnit hk with hgU | hkU
  · right
    obtain ⟨u, hu⟩ := hgU
    have hbez : g = Φ₁₃ * EuclideanDomain.gcdA Φ₁₃ F + F * EuclideanDomain.gcdB Φ₁₃ F :=
      EuclideanDomain.gcd_eq_gcd_ab Φ₁₃ F
    refine ⟨EuclideanDomain.gcdA Φ₁₃ F * (↑u⁻¹ : ℚ[X]), EuclideanDomain.gcdB Φ₁₃ F * (↑u⁻¹ : ℚ[X]), ?_⟩
    have h1 : (Φ₁₃ * EuclideanDomain.gcdA Φ₁₃ F + F * EuclideanDomain.gcdB Φ₁₃ F) * (↑u⁻¹ : ℚ[X]) =
        g * (↑u⁻¹ : ℚ[X]) := congr_arg (fun x => x * (↑u⁻¹ : ℚ[X])) hbez.symm
    rw [← hu, Units.mul_inv] at h1
    linear_combination h1
  · left
    obtain ⟨u, hu⟩ := hkU
    have hΦg : Φ₁₃ ∣ g := ⟨↑u⁻¹, by rw [hk, mul_assoc, ← hu, Units.mul_inv, mul_one]⟩
    exact hΦg.trans hg2

private lemma aeval_ζ₉_eq_zero_of_aeval_ζ₁_eq_zero (F : ℚ[X])
    (hF : Polynomial.aeval ζ₁ F = 0) : Polynomial.aeval ζ₉ F = 0 := by
  have hdvd : Φ₁₃ ∣ F := by
    rcases Φ₁₃_dvd_or_isCoprime F with h | hcop
    · exact h
    · obtain ⟨u, v, huv⟩ := hcop
      have h0 := congr_arg (Polynomial.aeval ζ₁) huv
      simp [aeval_ζ₁_Φ₁₃, hF] at h0
  obtain ⟨q, rfl⟩ := hdvd
  simp [aeval_ζ₉_Φ₁₃]

private lemma exists_poly_inv (D : ℚ[X]) (hD : Polynomial.aeval ζ₁ D ≠ 0) :
    ∃ V : ℚ[X], Polynomial.aeval ζ₁ (D * V) = 1 ∧ Polynomial.aeval ζ₉ (D * V) = 1 := by
  have hcop : IsCoprime Φ₁₃ D := by
    rcases Φ₁₃_dvd_or_isCoprime D with ⟨q, rfl⟩ | hcop
    · exfalso; apply hD; simp [aeval_ζ₁_Φ₁₃]
    · exact hcop
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨v, ?_, ?_⟩
  · have h1 := congr_arg (Polynomial.aeval ζ₁) huv
    simp only [map_add, map_mul, aeval_ζ₁_Φ₁₃, mul_zero, zero_add, map_one] at h1
    rw [map_mul, mul_comm]; exact h1
  · have h9 := congr_arg (Polynomial.aeval ζ₉) huv
    simp only [map_add, map_mul, aeval_ζ₉_Φ₁₃, mul_zero, zero_add, map_one] at h9
    rw [map_mul, mul_comm]; exact h9

private noncomputable def S (m : ℕ) : ℚ[X] :=
  (-Polynomial.X ^ 7) ^ m - (-Polynomial.X ^ 6) ^ m

private lemma neg_ζ₁_pow_7 : -ζ₁ ^ 7 = Complex.exp (Real.pi * Complex.I / 13) := by
  unfold ζ₁
  rw [← Complex.exp_nat_mul]
  have h1 : ((7 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 13) =
      Real.pi * Complex.I / 13 + Real.pi * Complex.I := by
    push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private lemma neg_ζ₁_pow_6 : -ζ₁ ^ 6 = Complex.exp (-(Real.pi * Complex.I / 13)) := by
  unfold ζ₁
  rw [← Complex.exp_nat_mul]
  have h1 : ((6 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 13) =
      -(Real.pi * Complex.I / 13) + Real.pi * Complex.I := by
    push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private lemma neg_ζ₉_pow_7 : -ζ₉ ^ 7 = Complex.exp (9 * Real.pi * Complex.I / 13) := by
  unfold ζ₉ ζ₁
  rw [← pow_mul, ← Complex.exp_nat_mul]
  have h1 : ((9 * 7 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 13) =
      9 * Real.pi * Complex.I / 13 + Real.pi * Complex.I + ((4 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
    Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  ring

private lemma neg_ζ₉_pow_6 : -ζ₉ ^ 6 = Complex.exp (-(9 * Real.pi * Complex.I / 13)) := by
  unfold ζ₉ ζ₁
  rw [← pow_mul, ← Complex.exp_nat_mul]
  have h1 : ((9 * 6 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 13) =
      -(9 * Real.pi * Complex.I / 13) + Real.pi * Complex.I + ((4 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
    Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  ring

private lemma aeval_ζ₁_S (m : ℕ) :
    Polynomial.aeval ζ₁ (S m) = 2 * Complex.I * ((Real.sin (Real.pi * m / 13) : ℝ) : ℂ) := by
  unfold S
  simp only [map_sub, map_pow, map_neg, Polynomial.aeval_X]
  rw [neg_ζ₁_pow_7, neg_ζ₁_pow_6, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have harg : (m : ℂ) * (Real.pi * Complex.I / 13) =
      ((Real.pi * m / 13 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have harg' : (m : ℂ) * -(Real.pi * Complex.I / 13) =
      -(((Real.pi * m / 13 : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, harg', Complex.ofReal_sin, Complex.sin]
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp
  field_simp
  rw [Complex.I_sq]
  ring

private lemma aeval_ζ₉_S (m : ℕ) :
    Polynomial.aeval ζ₉ (S m) = 2 * Complex.I * ((Real.sin (9 * Real.pi * m / 13) : ℝ) : ℂ) := by
  unfold S
  simp only [map_sub, map_pow, map_neg, Polynomial.aeval_X]
  rw [neg_ζ₉_pow_7, neg_ζ₉_pow_6, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have harg : (m : ℂ) * (9 * Real.pi * Complex.I / 13) =
      ((9 * Real.pi * m / 13 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have harg' : (m : ℂ) * -(9 * Real.pi * Complex.I / 13) =
      -(((9 * Real.pi * m / 13 : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, harg', Complex.ofReal_sin, Complex.sin]
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp
  field_simp
  rw [Complex.I_sq]
  ring

private lemma sin_pi_mul_div13_pos {m : ℕ} (hm1 : 1 ≤ m) (hm12 : m ≤ 12) :
    0 < Real.sin (Real.pi * m / 13) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    positivity
  · have : (m : ℝ) ≤ 12 := by exact_mod_cast hm12
    nlinarith [Real.pi_pos]

private noncomputable def b1 (m : ℕ) : ℝ := bracket 4 3 m
private noncomputable def b9 (m : ℕ) : ℝ := Real.sin (9 * Real.pi * m / 13)

private lemma b1_eq (m : ℕ) : b1 m = Real.sin (Real.pi * m / 13) := by
  unfold b1 bracket
  congr 1
  norm_num

private lemma b1_pos {m : ℕ} (hm1 : 1 ≤ m) (hm12 : m ≤ 12) : 0 < b1 m := by
  rw [b1_eq]; exact sin_pi_mul_div13_pos hm1 hm12

private lemma b9_2 : b9 2 = -Real.sin (5 * Real.pi / 13) := by
  unfold b9
  have h : 9 * Real.pi * (2 : ℕ) / 13 = 5 * Real.pi / 13 + Real.pi := by push_cast; ring
  rw [h, Real.sin_add_pi]

private lemma b9_3 : b9 3 = Real.sin (Real.pi / 13) := by
  unfold b9
  have h : 9 * Real.pi * (3 : ℕ) / 13 = Real.pi / 13 + 2 * Real.pi := by push_cast; ring
  rw [h, Real.sin_add_two_pi]

private lemma b9_4 : b9 4 = Real.sin (3 * Real.pi / 13) := by
  unfold b9
  have h : 9 * Real.pi * (4 : ℕ) / 13 = (Real.pi - 3 * Real.pi / 13) + 2 * Real.pi := by
    push_cast; ring
  rw [h, Real.sin_add_two_pi, Real.sin_pi_sub]

private lemma b9_5 : b9 5 = -Real.sin (6 * Real.pi / 13) := by
  unfold b9
  have h : 9 * Real.pi * (5 : ℕ) / 13 = (6 * Real.pi / 13 + Real.pi) + 2 * Real.pi := by
    push_cast; ring
  rw [h, Real.sin_add_two_pi, Real.sin_add_pi]

private lemma b9_6 : b9 6 = Real.sin (2 * Real.pi / 13) := by
  unfold b9
  have h : 9 * Real.pi * (6 : ℕ) / 13 = 2 * Real.pi / 13 + ((2 : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h, Real.sin_add_nat_mul_two_pi]

private lemma a_eval_1 : a b1 4 3 1 = b1 2 / b1 5 := by
  unfold a sineFact
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have h1 : b1 1 ≠ 0 := (b1_pos (by omega) (by omega)).ne'
  have h3 : b1 3 ≠ 0 := (b1_pos (by omega) (by omega)).ne'
  have h4 : b1 4 ≠ 0 := (b1_pos (by omega) (by omega)).ne'
  have h5 : b1 5 ≠ 0 := (b1_pos (by omega) (by omega)).ne'
  field_simp

private lemma a_eval_2 : a b1 4 3 2 = (b1 2 * b1 3) / (b1 4 * b1 5) := by
  unfold a sineFact
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have h1 : b1 1 ≠ 0 := (b1_pos (by omega) (by omega)).ne'
  have h4 : b1 4 ≠ 0 := (b1_pos (by omega) (by omega)).ne'
  have h5 : b1 5 ≠ 0 := (b1_pos (by omega) (by omega)).ne'
  field_simp

private lemma a_eval_3 : a b1 4 3 3 = b1 2 / b1 5 := by
  unfold a sineFact
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have h1 : b1 1 ≠ 0 := (b1_pos (by omega) (by omega)).ne'
  have h3 : b1 3 ≠ 0 := (b1_pos (by omega) (by omega)).ne'
  have h4 : b1 4 ≠ 0 := (b1_pos (by omega) (by omega)).ne'
  have h5 : b1 5 ≠ 0 := (b1_pos (by omega) (by omega)).ne'
  field_simp

private lemma target_eval_1 : target b1 4 3 1 = 1 - (b1 2 * b1 6) / (b1 3 * b1 5) := by
  unfold target
  rfl

private noncomputable def x9 (i : Idx 4) : ℝ :=
  if i.val = 2 then (b9 2 * b9 3) / (b9 4 * b9 5) else b9 2 / b9 5

private noncomputable def T9 : ℝ := 1 - (b9 2 * b9 6) / (b9 3 * b9 5)

private lemma x9_mem_Ioo (i : Idx 4) : 0 < x9 i ∧ x9 i < 1 := by
  have hs1 : 0 < Real.sin (Real.pi / 13) := by
    simpa using sin_pi_mul_div13_pos (m := 1) (by omega) (by omega)
  have hs3 : 0 < Real.sin (3 * Real.pi / 13) := by
    simpa [mul_comm] using sin_pi_mul_div13_pos (m := 3) (by omega) (by omega)
  have hs5 : 0 < Real.sin (5 * Real.pi / 13) := by
    simpa [mul_comm] using sin_pi_mul_div13_pos (m := 5) (by omega) (by omega)
  have hs6 : 0 < Real.sin (6 * Real.pi / 13) := by
    simpa [mul_comm] using sin_pi_mul_div13_pos (m := 6) (by omega) (by omega)
  have h56 : Real.sin (5 * Real.pi / 13) < Real.sin (6 * Real.pi / 13) := by
    apply Real.sin_lt_sin_of_lt_of_le_pi_div_two
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  have h13 : Real.sin (Real.pi / 13) < Real.sin (3 * Real.pi / 13) := by
    apply Real.sin_lt_sin_of_lt_of_le_pi_div_two
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  unfold x9
  split_ifs
  · rw [b9_2, b9_3, b9_4, b9_5]
    have hsimp : (-Real.sin (5 * Real.pi / 13) * Real.sin (Real.pi / 13)) /
        (Real.sin (3 * Real.pi / 13) * -Real.sin (6 * Real.pi / 13)) =
        (Real.sin (5 * Real.pi / 13) * Real.sin (Real.pi / 13)) /
        (Real.sin (3 * Real.pi / 13) * Real.sin (6 * Real.pi / 13)) := by
      ring
    rw [hsimp]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    nlinarith
  · rw [b9_2, b9_5, neg_div_neg_eq]
    exact ⟨by positivity, (div_lt_one hs6).mpr h56⟩

private lemma T9_neg : T9 < 0 := by
  unfold T9
  rw [b9_2, b9_3, b9_5, b9_6]
  have hs1 : 0 < Real.sin (Real.pi / 13) := by
    simpa using sin_pi_mul_div13_pos (m := 1) (by omega) (by omega)
  have hs4 : 0 < Real.sin (4 * Real.pi / 13) := by
    simpa [mul_comm] using sin_pi_mul_div13_pos (m := 4) (by omega) (by omega)
  have hs6 : 0 < Real.sin (6 * Real.pi / 13) := by
    simpa [mul_comm] using sin_pi_mul_div13_pos (m := 6) (by omega) (by omega)
  have h2sin : Real.sin (2 * Real.pi / 13) =
      2 * Real.sin (Real.pi / 13) * Real.cos (Real.pi / 13) := by
    rw [show 2 * Real.pi / 13 = 2 * (Real.pi / 13) by ring, Real.sin_two_mul]
  have hprod : 2 * Real.sin (5 * Real.pi / 13) * Real.cos (Real.pi / 13) =
      Real.sin (6 * Real.pi / 13) + Real.sin (4 * Real.pi / 13) := by
    have hadd := Real.sin_add (5 * Real.pi / 13) (Real.pi / 13)
    have hsub := Real.sin_sub (5 * Real.pi / 13) (Real.pi / 13)
    rw [show 5 * Real.pi / 13 + Real.pi / 13 = 6 * Real.pi / 13 by ring] at hadd
    rw [show 5 * Real.pi / 13 - Real.pi / 13 = 4 * Real.pi / 13 by ring] at hsub
    linarith
  have hgt : 1 < (-Real.sin (5 * Real.pi / 13) * Real.sin (2 * Real.pi / 13)) /
      (Real.sin (Real.pi / 13) * -Real.sin (6 * Real.pi / 13)) := by
    rw [show (-Real.sin (5 * Real.pi / 13) * Real.sin (2 * Real.pi / 13)) /
        (Real.sin (Real.pi / 13) * -Real.sin (6 * Real.pi / 13)) =
        (Real.sin (5 * Real.pi / 13) * Real.sin (2 * Real.pi / 13)) /
        (Real.sin (Real.pi / 13) * Real.sin (6 * Real.pi / 13)) by ring]
    rw [one_lt_div (by positivity), h2sin]
    nlinarith
  linarith

private lemma outerProd_x9_pos (L : List (Factor 4)) : 0 < outerProd x9 L := by
  unfold outerProd
  apply List.prod_pos
  intro r hr
  rw [List.mem_map] at hr
  obtain ⟨t, _, rfl⟩ := hr
  unfold factor
  have hp_pos : 0 < x9 t.2.1 * (t.2.2.map x9).prod := by
    apply mul_pos (x9_mem_Ioo t.2.1).1
    apply List.prod_pos
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨i, _, rfl⟩ := hy
    exact (x9_mem_Ioo i).1
  have hp_lt : x9 t.2.1 * (t.2.2.map x9).prod < 1 := by
    have hprod_le : (t.2.2.map x9).prod ≤ 1 := by
      induction t.2.2 with
      | nil => simp
      | cons i tl ih =>
        simp only [List.map_cons, List.prod_cons]
        have hi := x9_mem_Ioo i
        have htl : 0 ≤ (tl.map x9).prod := by
          apply List.prod_nonneg
          intro y hy
          rw [List.mem_map] at hy
          obtain ⟨j, _, rfl⟩ := hy
          exact (x9_mem_Ioo j).1.le
        nlinarith
    have hi := x9_mem_Ioo t.2.1
    nlinarith
  split_ifs <;> linarith

private noncomputable def polyFactor (px : Idx 4 → ℚ[X]) (t : Factor 4) : ℚ[X] :=
  let p := px t.2.1 * (t.2.2.map px).prod
  if t.1 then 1 + p else 1 - p

private noncomputable def polyOuterProd (px : Idx 4 → ℚ[X]) (L : List (Factor 4)) : ℚ[X] :=
  (L.map (polyFactor px)).prod

private lemma aeval_polyOuterProd {z : ℂ} {px : Idx 4 → ℚ[X]} {x : Idx 4 → ℝ}
    (hx : ∀ i, Polynomial.aeval z (px i) = (x i : ℂ)) (L : List (Factor 4)) :
    Polynomial.aeval z (polyOuterProd px L) = (outerProd x L : ℂ) := by
  unfold polyOuterProd outerProd
  induction L with
  | nil => simp
  | cons t tl ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, Complex.ofReal_mul]
    rw [ih]
    congr 1
    unfold polyFactor factor
    have hprod : Polynomial.aeval z (t.2.2.map px).prod = ((t.2.2.map x).prod : ℂ) := by
      induction t.2.2 with
      | nil => simp
      | cons i rest ihr =>
        simp only [List.map_cons, List.prod_cons, map_mul, Complex.ofReal_mul, hx, ihr]
    split_ifs <;> simp [hx, hprod]

private lemma aeval_ζ₁_S_ne_zero {m : ℕ} (hm1 : 1 ≤ m) (hm12 : m ≤ 12) :
    Polynomial.aeval ζ₁ (S m) ≠ 0 := by
  rw [aeval_ζ₁_S]
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp
  have hsin : ((Real.sin (Real.pi * m / 13) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sin_pi_mul_div13_pos hm1 hm12).ne'
  exact mul_ne_zero h2I hsin

private lemma b9_ne_zero_of_mem {m : ℕ} (hm : m = 3 ∨ m = 4 ∨ m = 5) : b9 m ≠ 0 := by
  rcases hm with rfl | rfl | rfl
  · rw [b9_3]
    have h := sin_pi_mul_div13_pos (m := 1) (by omega) (by omega)
    simpa using h.ne'
  · rw [b9_4]
    have h := sin_pi_mul_div13_pos (m := 3) (by omega) (by omega)
    simpa [mul_comm] using h.ne'
  · rw [b9_5]
    have h := sin_pi_mul_div13_pos (m := 6) (by omega) (by omega)
    exact neg_ne_zero.mpr (by simpa [mul_comm] using h.ne')

end OMA.P_mo_29478

open OMA.P_mo_29478 OMA.S_mo_29478 in
open scoped Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_29478.main) := by
  intro hmain
  obtain ⟨P, Q, hQne, heq⟩ := hmain 4 3 (by omega) (by omega) ⟨1, by omega, by omega⟩
  have hS3 : Polynomial.aeval ζ₁ (S 3) ≠ 0 := aeval_ζ₁_S_ne_zero (by omega) (by omega)
  have hS4 : Polynomial.aeval ζ₁ (S 4) ≠ 0 := aeval_ζ₁_S_ne_zero (by omega) (by omega)
  have hS5 : Polynomial.aeval ζ₁ (S 5) ≠ 0 := aeval_ζ₁_S_ne_zero (by omega) (by omega)
  obtain ⟨V3, hV3_1, hV3_9⟩ := exists_poly_inv (S 3) hS3
  obtain ⟨V4, hV4_1, hV4_9⟩ := exists_poly_inv (S 4) hS4
  obtain ⟨V5, hV5_1, hV5_9⟩ := exists_poly_inv (S 5) hS5
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp
  have inv1 : ∀ {m : ℕ} {V : ℚ[X]}, Polynomial.aeval ζ₁ (S m * V) = 1 →
      Polynomial.aeval ζ₁ V = (2 * Complex.I * (b1 m : ℂ))⁻¹ := by
    intro m V hV
    rw [map_mul, aeval_ζ₁_S, ← b1_eq] at hV
    exact eq_inv_of_mul_eq_one_right hV
  have inv9 : ∀ {m : ℕ} {V : ℚ[X]}, Polynomial.aeval ζ₉ (S m * V) = 1 →
      Polynomial.aeval ζ₉ V = (2 * Complex.I * (b9 m : ℂ))⁻¹ := by
    intro m V hV
    rw [map_mul, aeval_ζ₉_S] at hV
    exact eq_inv_of_mul_eq_one_right hV
  have hV3_1' := inv1 hV3_1
  have hV4_1' := inv1 hV4_1
  have hV5_1' := inv1 hV5_1
  have hV3_9' := inv9 hV3_9
  have hV4_9' := inv9 hV4_9
  have hV5_9' := inv9 hV5_9
  let px : Idx 4 → ℚ[X] := fun i =>
    if i.val = 2 then S 2 * S 3 * V4 * V5 else S 2 * V5
  let pT : ℚ[X] := 1 - S 2 * S 6 * V3 * V5
  have hpx1 : ∀ i : Idx 4, Polynomial.aeval ζ₁ (px i) = (a b1 4 3 i.val : ℂ) := by
    intro ⟨iv, hi1, hi4⟩
    have hcase : iv = 1 ∨ iv = 2 ∨ iv = 3 := by omega
    rcases hcase with rfl | rfl | rfl
    · simp only [px, show (1 : ℕ) ≠ 2 by omega, ↓reduceIte, map_mul, aeval_ζ₁_S, ← b1_eq,
        hV5_1', a_eval_1, Complex.ofReal_div]
      have hb5 : (b1 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (b1_pos (by omega) (by omega)).ne'
      field_simp
    · simp only [px, ↓reduceIte, map_mul, aeval_ζ₁_S, ← b1_eq, hV4_1', hV5_1', a_eval_2,
        Complex.ofReal_div, Complex.ofReal_mul]
      have hb4 : (b1 4 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (b1_pos (by omega) (by omega)).ne'
      have hb5 : (b1 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (b1_pos (by omega) (by omega)).ne'
      field_simp
    · simp only [px, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, map_mul, aeval_ζ₁_S, ← b1_eq,
        hV5_1', a_eval_3, Complex.ofReal_div]
      have hb5 : (b1 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (b1_pos (by omega) (by omega)).ne'
      field_simp
  have hpx9 : ∀ i : Idx 4, Polynomial.aeval ζ₉ (px i) = (x9 i : ℂ) := by
    intro i
    unfold x9
    dsimp only [px]
    split_ifs
    · simp only [map_mul, aeval_ζ₉_S, hV4_9', hV5_9', Complex.ofReal_div, Complex.ofReal_mul]
      have hb4 : (b9 4 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (b9_ne_zero_of_mem (Or.inr (Or.inl rfl)))
      have hb5 : (b9 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (b9_ne_zero_of_mem (Or.inr (Or.inr rfl)))
      change (2 * Complex.I * (b9 2 : ℂ)) * (2 * Complex.I * (b9 3 : ℂ)) *
        (2 * Complex.I * (b9 4 : ℂ))⁻¹ * (2 * Complex.I * (b9 5 : ℂ))⁻¹ =
        ((b9 2 : ℂ) * (b9 3 : ℂ)) / ((b9 4 : ℂ) * (b9 5 : ℂ))
      field_simp
    · simp only [map_mul, aeval_ζ₉_S, hV5_9', Complex.ofReal_div]
      have hb5 : (b9 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (b9_ne_zero_of_mem (Or.inr (Or.inr rfl)))
      change (2 * Complex.I * (b9 2 : ℂ)) * (2 * Complex.I * (b9 5 : ℂ))⁻¹ =
        (b9 2 : ℂ) / (b9 5 : ℂ)
      field_simp
  have hpT1 : Polynomial.aeval ζ₁ pT = (target b1 4 3 1 : ℂ) := by
    simp only [pT, map_sub, map_one, map_mul, aeval_ζ₁_S, ← b1_eq, hV3_1', hV5_1',
      target_eval_1, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
      Complex.ofReal_mul]
    have hb3 : (b1 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (b1_pos (by omega) (by omega)).ne'
    have hb5 : (b1 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (b1_pos (by omega) (by omega)).ne'
    field_simp
  have hpT9 : Polynomial.aeval ζ₉ pT = (T9 : ℂ) := by
    simp only [pT, T9, map_sub, map_one, map_mul, aeval_ζ₉_S, hV3_9', hV5_9',
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_mul]
    have hb3 : (b9 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (b9_ne_zero_of_mem (Or.inl rfl))
    have hb5 : (b9 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (b9_ne_zero_of_mem (Or.inr (Or.inr rfl)))
    change 1 - (2 * Complex.I * (b9 2 : ℂ)) * (2 * Complex.I * (b9 6 : ℂ)) *
      (2 * Complex.I * (b9 3 : ℂ))⁻¹ * (2 * Complex.I * (b9 5 : ℂ))⁻¹ =
      1 - ((b9 2 : ℂ) * (b9 6 : ℂ)) / ((b9 3 : ℂ) * (b9 5 : ℂ))
    field_simp
  have hQne' : outerProd (fun i : Idx 4 => a b1 4 3 i.val) Q ≠ 0 := hQne
  have hmul : target b1 4 3 1 * outerProd (fun i : Idx 4 => a b1 4 3 i.val) Q =
      outerProd (fun i : Idx 4 => a b1 4 3 i.val) P := by
    have hmul' : target b1 4 3 1 =
        outerProd (fun i : Idx 4 => a b1 4 3 i.val) P /
        outerProd (fun i : Idx 4 => a b1 4 3 i.val) Q := heq
    rw [hmul', div_mul_cancel₀ _ hQne']
  let F : ℚ[X] := pT * polyOuterProd px Q - polyOuterProd px P
  have hF1 : Polynomial.aeval ζ₁ F = 0 := by
    simp only [F, map_sub, map_mul, hpT1, aeval_polyOuterProd hpx1]
    rw [← Complex.ofReal_mul, hmul, sub_self]
  have hF9 : Polynomial.aeval ζ₉ F = 0 := aeval_ζ₉_eq_zero_of_aeval_ζ₁_eq_zero F hF1
  simp only [F, map_sub, map_mul, hpT9, aeval_polyOuterProd hpx9, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.ofReal_eq_zero] at hF9
  have heq9 : T9 * outerProd x9 Q = outerProd x9 P := sub_eq_zero.mp hF9
  have hneg : T9 * outerProd x9 Q < 0 := mul_neg_of_neg_of_pos T9_neg (outerProd_x9_pos Q)
  have hpos : 0 < outerProd x9 P := outerProd_x9_pos P
  linarith
