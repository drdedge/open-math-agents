import OMAStatements.S_oeis_a005259
open Polynomial Finset OMA.S_oeis_a005259
-- Credit: @drdedge
-- Compare the integral polynomial mod p and mod p² in any factorization.
-- Each positive-degree factor reduces to a unit mod p. The coefficients of
-- their product modulo p² therefore force opposite normalized leading
-- coefficients, which is impossible when their product is a nonzero square
-- and -1 is a nonsquare. Lucas and Legendre extend p-1 to p^r*(p-1).
namespace OMA.R_oeis_a005259_R1

private theorem cross {p : ℕ} [Fact p.Prime] {f g h : ℤ[X]} (eqn : f = g * h)
    (hm : f.map (Int.castRingHom (ZMod p)) = 1) (h0 : f.coeff 0 = 1)
    (hs : ∀ i : ℕ, 0 < i → (p : ℤ)^2 ∣ f.coeff i) :
    (∀ i : ℕ, 0 < i → (p : ℤ) ∣ g.coeff i) ∧
    (∀ i : ℕ, 0 < i → (p : ℤ) ∣ h.coeff i) ∧
    (∀ i : ℕ, 0 < i → (p : ℤ)^2 ∣ g.coeff i + h.coeff i) := by
  have hm' : IsUnit ((g.map (Int.castRingHom (ZMod p))) * h.map (Int.castRingHom (ZMod p))) := by
    rw [← Polynomial.map_mul, ← eqn, hm]
    exact isUnit_one
  have dv (t : ℤ[X]) (ht : IsUnit (t.map (Int.castRingHom (ZMod p)))) (i : ℕ) (hi : 0 < i) :
      (p : ℤ) ∣ t.coeff i := by
    have hh := coeff_eq_zero_of_natDegree_lt (p := t.map (Int.castRingHom (ZMod p)))
      (natDegree_eq_zero_of_isUnit ht ▸ hi : (t.map (Int.castRingHom (ZMod p))).natDegree < i)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa only [coeff_map, Int.coe_castRingHom] using hh)
  have dg := dv g (IsUnit.mul_iff.mp hm').1
  have dh := dv h (IsUnit.mul_iff.mp hm').2
  refine ⟨dg, dh, ?_⟩
  have divC (t : ℤ[X]) (hc : ∀ i : ℕ, 0 < i → (p : ℤ) ∣ t.coeff i) :
      C (p : ℤ) ∣ t - C (t.coeff 0) := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    cases i with
    | zero => simp
    | succ j => simpa only [coeff_sub, coeff_C, if_neg (Nat.succ_ne_zero _), sub_zero] using hc (j+1) (by omega)
  have hdv := mul_dvd_mul (divC g dg) (divC h dh)
  rw [← map_mul, ← sq] at hdv
  have hzero : g.coeff 0 * h.coeff 0 = 1 := by rw [← mul_coeff_zero, ← eqn, h0]
  intro i hi
  have ht := (C_dvd_iff_dvd_coeff _ _).mp hdv i
  have hr : (g - C (g.coeff 0)) * (h - C (h.coeff 0)) =
      f - (C (g.coeff 0) * h + C (h.coeff 0) * g) + C (g.coeff 0 * h.coeff 0) := by
    rw [eqn, map_mul]
    ring
  rw [hr] at ht
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_C, if_neg (Nat.ne_of_gt hi), add_zero] at ht
  have hd := dvd_sub (hs i hi) ht
  rw [sub_sub_cancel] at hd
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hzero with hz | hz
  · simpa [hz.1,hz.2,add_comm] using hd
  · simpa only [hz.1,hz.2,neg_one_mul,← neg_add,dvd_neg,add_comm] using hd

private theorem contradiction_mod {p : ℕ} [Fact p.Prime] (h3 : p % 4 = 3)
    {u v w : ℤ} (huv : u*v = w^2) (hs : (p : ℤ) ∣ u+v) (hw : ¬ (p : ℤ) ∣ w) : False := by
  have hw' : (w : ZMod p) ≠ 0 := by simpa only [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd] using hw
  have hsum : (u : ZMod p) + v = 0 := by
    simpa only [Int.cast_add] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hs
  have hmul : (u : ZMod p) * v = (w : ZMod p)^2 := by exact_mod_cast congrArg (fun z : ℤ => (z : ZMod p)) huv
  have hv : (v : ZMod p) = -u := by linear_combination hsum
  rw [hv] at hmul
  apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (p := p) (y := (u : ZMod p) / (w : ZMod p)) _ h3
  field_simp
  linear_combination -hmul

private theorem irreducible_at_three_mod_four {p : ℕ} (hp : p.Prime) (h3 : p%4 = 3)
    (f : ℤ[X]) (hpos : 0 < f.natDegree) (h0 : f.coeff 0 = 1)
    (hs : ∀ i : ℕ, 0 < i → (p : ℤ)^2 ∣ f.coeff i)
    (c : ℤ) (hlc : f.leadingCoeff = ((p : ℤ)*c)^2) (hw : ¬ (p : ℤ) ∣ c) :
    Irreducible f := by
  let : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hm : f.map (Int.castRingHom (ZMod p)) = 1 := by
    ext i
    rw [coeff_map]
    cases i with
    | zero => simp [h0]
    | succ i =>
      rw [coeff_one, if_neg (by omega)]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) (hs _ (by omega)))
  refine ⟨not_isUnit_of_natDegree_pos _ hpos, ?_⟩
  intro g h eqn
  by_contra! nonunit
  have hz : g.coeff 0 * h.coeff 0 = 1 := by rw [← mul_coeff_zero, ← eqn, h0]
  have hunit0 : IsUnit (g.coeff 0 * h.coeff 0) := hz ▸ isUnit_one
  have degpos (t : ℤ[X]) (ht : ¬ IsUnit t) (ht0 : IsUnit (t.coeff 0)) :
      0 < t.natDegree := by
    by_contra! hn
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hn)
    exact ht (he ▸ isUnit_C.mpr ht0)
  have gpos := degpos g nonunit.1 (IsUnit.mul_iff.mp hunit0).1
  have hpos' := degpos h nonunit.2 (IsUnit.mul_iff.mp hunit0).2
  obtain ⟨dg,dh,ds⟩ := cross eqn hm h0 hs
  obtain ⟨u,hu⟩ := dg _ gpos
  obtain ⟨v,hv⟩ := dh _ hpos'
  change g.leadingCoeff = (p : ℤ)*u at hu
  change h.leadingCoeff = (p : ℤ)*v at hv
  have huv : u*v = c^2 := by
    have he : ((p : ℤ)*u)*((p : ℤ)*v) = ((p : ℤ)*c)^2 := by
      rw [← hu, ← hv, ← leadingCoeff_mul, ← eqn, hlc]
    apply mul_left_cancel₀ (pow_ne_zero 2 hp0 : (p : ℤ)^2 ≠ 0)
    linear_combination he
  have hcancel (s : ℤ) (hh : (p : ℤ)^2 ∣ (p : ℤ)*s) : (p : ℤ) ∣ s :=
    (mul_dvd_mul_iff_left hp0).mp (by simpa only [pow_two] using hh)
  have hdu : ¬ (p : ℤ) ∣ u := fun d => hw (hpr.dvd_of_dvd_pow (huv ▸ dvd_mul_of_dvd_left d v))
  have hdv : ¬ (p : ℤ) ∣ v := fun d => hw (hpr.dvd_of_dvd_pow (huv ▸ dvd_mul_of_dvd_right d u))
  rcases lt_trichotomy g.natDegree h.natDegree with lt | eq | gt
  · have hh := ds _ hpos'
    rw [coeff_eq_zero_of_natDegree_lt lt, zero_add, ← leadingCoeff, hv] at hh
    exact hdv (hcancel v hh)
  · have hh := ds _ gpos
    change (p : ℤ)^2 ∣ g.leadingCoeff + h.coeff g.natDegree at hh
    rw [eq, ← leadingCoeff, hu,hv, ← mul_add] at hh
    exact contradiction_mod h3 huv (hcancel (u+v) hh) hw
  · have hh := ds _ gpos
    rw [coeff_eq_zero_of_natDegree_lt gt, add_zero, ← leadingCoeff, hu] at hh
    exact hdu (hcancel u hh)

private theorem digit_div {p : ℕ} (hp : p.Prime) (r : ℕ) :
    let n := p^r*(p-1)
    ∀ k, 0 < k → k ≤ n → p ∣ n.choose k * (n+k).choose k := by
  let : Fact p.Prime := ⟨hp⟩
  have hp0 := hp.pos
  induction r with
  | zero =>
    dsimp only
    intro k hk hkn
    simp only [pow_zero,one_mul] at hkn ⊢
    exact dvd_mul_of_dvd_right (hp.dvd_choose (by omega) (by omega) (by omega)) _
  | succ r ih =>
    let m := p^r*(p-1)
    have he : p^(r+1)*(p-1) = p*m := by dsimp [m]; ring
    dsimp only
    intro k hk hkn
    rw [he] at hkn ⊢
    by_cases d : p ∣ k
    · obtain ⟨j,rfl⟩ := d
      have jpos : 0 < j := Nat.pos_of_mul_pos_left hk
      have jm : j ≤ m := Nat.le_of_mul_le_mul_left hkn hp0
      have hdiv := ih j jpos jm
      have h1 := Choose.choose_mul_mul_modEq_choose_nat (p := p) (a := m) (b := j)
      have h2 := Choose.choose_mul_mul_modEq_choose_nat (p := p) (a := m+j) (b := j)
      rw [← Nat.mul_add]
      exact Nat.modEq_zero_iff_dvd.mp ((h1.mul h2).trans (Nat.modEq_zero_iff_dvd.mpr hdiv))
    · have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p*m) (k := k)
      rw [Nat.mul_mod_right, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero
        (fun eq => d (Nat.dvd_of_mod_eq_zero eq))), zero_mul] at h
      exact dvd_mul_of_dvd_left (Nat.modEq_zero_iff_dvd.mp h) _

private theorem central_val_mul {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ((p*n+p*n).choose (p*n)).factorization p = ((n+n).choose n).factorization p := by
  have val (m : ℕ) : ((m+m).choose m).factorization p + m.factorial.factorization p +
      m.factorial.factorization p = (m+m).factorial.factorization p := by
    have he := congrArg (fun z : ℕ => z.factorization p) (Nat.add_choose_mul_factorial_mul_factorial m m)
    simpa [Nat.factorization_mul, Nat.factorial_ne_zero, (Nat.choose_pos (Nat.le_add_left m m)).ne'] using he
  have h1 := val n
  have h2 := val (p*n)
  rw [← Nat.mul_add, Nat.factorization_factorial_mul hp, Nat.factorization_factorial_mul hp] at h2
  rw [← Nat.mul_add]
  omega

private theorem central_val {p : ℕ} (hp : p.Prime) (r : ℕ) :
    let n := p^r*(p-1)
    ((n+n).choose n).factorization p ≤ 1 := by
  induction r with
  | zero =>
    simp only [pow_zero,one_mul]
    exact Nat.factorization_choose_le_one (by have := hp.two_le; nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega)])
  | succ r ih =>
    dsimp only
    rw [pow_succ', Nat.mul_assoc, central_val_mul hp]
    exact ih

theorem primeThree {p : ℕ} (hp : p.Prime) (h3 : p%4 = 3) (r : ℕ) :
    Irreducible (aperyPoly (p^r*(p-1))) := by
  let n := p^r*(p-1)
  have hn : 0 < n := Nat.mul_pos (pow_pos hp.pos _) (by have := hp.two_le; omega)
  let a := fun i : ℕ => n.choose i ^ 2 * (n+i).choose i ^ 2
  let f : ℤ[X] := ∑ k ∈ range (n+1), C (a k : ℤ) * X^k
  have hc (i : ℕ) : f.coeff i = if i ≤ n then (a i : ℤ) else 0 := by
    simp [f,finsetSum_coeff]
  have h0 : f.coeff 0 = 1 := by simp [hc,a]
  have ht : 0 < (n+n).choose n := Nat.choose_pos (by omega)
  have hdeg : f.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      simp [hc,not_le.mpr hj]
    · simpa [hc,a] using ht.ne'
  have hlead : f.leadingCoeff = ((n+n).choose n : ℤ)^2 := by simp [leadingCoeff,hdeg,hc,a]
  have hd : ∀ k, 0 < k → k ≤ n → p ∣ n.choose k * (n+k).choose k := digit_div hp r
  have hD : p ∣ (n+n).choose n := by
    simpa only [Nat.choose_self,one_mul] using hd n hn le_rfl
  obtain ⟨w,hw⟩ := hD
  have hnot : ¬ p ∣ w := by
    intro h
    have hsq : p^2 ∣ (n+n).choose n := by rw [hw,pow_two]; exact mul_dvd_mul_left _ h
    have hlo := (hp.pow_dvd_iff_le_factorization ht.ne').mp hsq
    have hhi : ((n+n).choose n).factorization p ≤ 1 := central_val hp r
    omega
  have hfirr : Irreducible f := by
    apply irreducible_at_three_mod_four hp h3 f (hdeg ▸ hn) h0 _ (w : ℤ)
    · rw [hlead,hw,Nat.cast_mul]
    · exact_mod_cast hnot
    · intro i hi
      by_cases hi' : i ≤ n
      · rw [hc,if_pos hi']
        simpa only [a, ← mul_pow, Nat.cast_pow, Nat.cast_mul] using (by exact_mod_cast pow_dvd_pow_of_dvd (hd i hi hi') 2 : (p : ℤ)^2 ∣ ((n.choose i : ℤ) * ((n+i).choose i : ℤ))^2)
      · simp [hc,hi']
  have primitive : f.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro c hc'
    apply isUnit_iff_dvd_one.mpr
    simpa only [h0] using (C_dvd_iff_dvd_coeff _ _).mp hc' 0
  have h := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast primitive).mp hfirr
  simpa [f,a,aperyPoly,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow] using h

/-- The odd prime powers approachable by a translated Eisenstein argument. -/
def H1 : Prop := ∀ p r : ℕ, p.Prime → p ≠ 2 → ¬ 2^(p-1) ≡ 1 [MOD p^2] →
  Irreducible (aperyPoly (p^(r+1)))

/-- Degrees outside the two prime-indexed families. -/
def H2 : Prop := ∀ n : ℕ, 1 < n →
  (∀ p r : ℕ, p.Prime → p ≠ 2 → ¬ 2^(p-1) ≡ 1 [MOD p^2] → n ≠ p^(r+1)) →
  (∀ p r : ℕ, p.Prime → p%4 = 3 → n ≠ p^r*(p-1)) → Irreducible (aperyPoly n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005259.main := by
  intro h1 h2 n hn
  by_cases hunit : n = 1
  · subst n
    convert (irreducible_C_mul_X_add_C (by norm_num : (4 : ℚ) ≠ 0) isRelPrime_one_right :
        Irreducible (C (4 : ℚ) * X + C 1)) using 1
    norm_num [aperyPoly,Finset.sum_range_succ,Nat.choose,add_comm]
    exact (Polynomial.C_eq_natCast 4).symm
  by_cases ha : ∃ p r : ℕ, p.Prime ∧ p ≠ 2 ∧ ¬ 2^(p-1) ≡ 1 [MOD p^2] ∧ n = p^(r+1)
  · obtain ⟨p,r,hp,ho,hw,rfl⟩ := ha
    exact h1 p r hp ho hw
  by_cases hb : ∃ p r : ℕ, p.Prime ∧ p%4=3 ∧ n = p^r*(p-1)
  · obtain ⟨p,r,hp,h3,rfl⟩ := hb
    exact primeThree hp h3 r
  exact h2 n (by omega) (fun p r hp ho hw he => ha ⟨p,r,hp,ho,hw,he⟩)
    (fun p r hp h3 he => hb ⟨p,r,hp,h3,he⟩)

end OMA.R_oeis_a005259_R1
