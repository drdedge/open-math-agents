import OMAStatements.S_mo_222365
import Mathlib

open OMA.S_mo_222365

theorem B5_222365_L (i : Fin 2) (φ ψ : MvPowerSeries (Fin 2) ℚ) :
    MvPowerSeries.coeff (Finsupp.single i 1) (φ * ψ) =
      MvPowerSeries.coeff 0 φ * MvPowerSeries.coeff (Finsupp.single i 1) ψ +
        MvPowerSeries.coeff (Finsupp.single i 1) φ * MvPowerSeries.coeff 0 ψ := by
  classical
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ]

theorem B5_222365_hb {K : Type*} [Field K] (q : K) : b q q = 0 := by
  simp [b, R2]

theorem B5_222365_P1 {K : Type*} [Field K] (q : K) (hq : Regular q) :
    a q q = q/(1-2*q) ∧ 1-a q q = (1-3*q)/(1-2*q) ∧
      c q q = -q^2*((1-2*q^2)/((1-2*q)*(1-3*q^2))) := by
  obtain ⟨h0, h1, h2, h3, h5, h6⟩ := hq
  have hqq : q - 2*q ≠ 0 := by
    intro h
    apply h0
    linear_combination -h
  refine ⟨?_, ?_, ?_⟩
  · simp only [a, R1]
    field_simp
  · have h2' : 1 - q*2 ≠ 0 := by
      intro h; apply h2; linear_combination h
    simp only [a, R1]
    field_simp
    ring1
  · simp only [c, R3]
    rw [show q - 2*q = -q by ring]
    field_simp

theorem OMA.solution : type_of% @OMA.S_mo_222365.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ q hq
    have hP1 := B5_222365_P1 q hq
    have hb := B5_222365_hb q
    obtain ⟨h0, h1, h2, h3, h5, h6⟩ := hq
    have hc : c q q ≠ 0 := by
      rw [hP1.2.2]
      exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 h0)) (div_ne_zero h5 (mul_ne_zero h2 h3))
    have h1a : 1 - a q q ≠ 0 := by
      rw [hP1.2.1]
      exact div_ne_zero h6 h2
    have hP2 : ∀ (f : K → K) (z : K),
        bad q f z - original q f z = (c z q / c q q)*(f q-original q f q) ∧
        good q f z - original q f z = (a z q / (1-a q q))*(original q f q-f q) ∧
        repaired q f z = original q f z := by
      intro f z
      refine ⟨?_, ?_, ?_⟩
      · simp only [bad, original, hb]
        field_simp
        try ring
      · simp only [good, original, hb]
        field_simp
        try ring
      · simp only [repaired, original, hb]
        field_simp
        try ring
    have hbadfix : ∀ g : K → K, bad q g q = g q := by
      intro g
      simp only [bad, hb]
      field_simp
      try ring
    have hqq : RegularAt q q :=
      ⟨h1, by intro h; apply h0; linear_combination -h, by intro h; apply h5; linear_combination h⟩
    refine ⟨hP1, fun f z _ => hP2 f z, ?_, ?_, ?_, ?_⟩
    · intro f n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', hbadfix, ih]
    · intro f hf z hz
      have e := (hP2 f z).1
      rw [hf q hqq, sub_self, mul_zero] at e
      rw [sub_eq_zero.mp e]
      exact hf z hz
    · intro f
      constructor
      · intro hg z hz
        have e := (hP2 f q).2.1
        rw [hg q hqq] at e
        have e2 : (f q - original q f q) * (1 - a q q) = a q q * (original q f q - f q) := by
          rw [e]
          field_simp
        have e3 : original q f q = f q := by linear_combination -e2
        have e4 := (hP2 f z).2.1
        rw [e3, sub_self, mul_zero, hg z hz] at e4
        exact (sub_eq_zero.mp e4).symm
      · intro hf z hz
        have e := (hP2 f z).2.1
        rw [hf q hqq, sub_self, mul_zero] at e
        rw [sub_eq_zero.mp e]
        exact hf z hz
    · intro z hz
      obtain ⟨hz1, hz2, hz3⟩ := hz
      have hqq2 : q - 2*q ≠ 0 := hqq.2.1
      have hqq3 : 1 - 2*q*q ≠ 0 := hqq.2.2
      have h2' : 1 - q*2 ≠ 0 := by
        intro h; apply h2; linear_combination h
      have h3' : 1 - q^2*3 ≠ 0 := by
        intro h; apply h3; linear_combination h
      have h5' : 1 - q^2*2 ≠ 0 := by
        intro h; apply h5; linear_combination h
      have hz2' : z - q*2 ≠ 0 := by
        intro h; apply hz2; linear_combination h
      have hz3' : 1 - q*z*2 ≠ 0 := by
        intro h; apply hz3; linear_combination h
      have hz3'' : 1 - z*q*2 ≠ 0 := by
        intro h; apply hz3; linear_combination h
      have hnq : -q ≠ 0 := neg_ne_zero.mpr h0
      simp only [bad, R0, a, b, c, R1, R2, R3, r0Denominator, r0Numerator]
      rw [show q - 2*q = -q by ring]
      generalize 1 - 2*q*z = w at hz3 ⊢
      field_simp
      ring1
  · intro q hq0 hq4
    have hq2 : q^2 < 1/16 := by nlinarith
    exact ⟨ne_of_gt hq0, ne_of_gt (by linarith), ne_of_gt (by linarith), ne_of_gt (by linarith),
      ne_of_gt (by linarith), ne_of_gt (by linarith)⟩
  · rintro ⟨f, hf⟩
    unfold BadFirstSeries at hf
    have hZ := congrArg (MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1)) hf
    have hQ := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)) hf
    have c0 : ∀ x : Series, MvPowerSeries.coeff 0 x = MvPowerSeries.constantCoeff x := fun x => rfl
    have dZQ : MvPowerSeries.constantCoeff (denominator0 Z Q) = 1 := by
      simp [denominator0, r0Denominator, Q, Z]
    have dQQ : MvPowerSeries.constantCoeff (denominator0 Q Q) = 1 := by
      simp [denominator0, r0Denominator, Q]
    have nZQ : MvPowerSeries.constantCoeff (numerator0 Z Q) = 1 := by
      simp [numerator0, r0Numerator, Q, Z]
    have nQQ : MvPowerSeries.constantCoeff (numerator0 Q Q) = 1 := by
      simp [numerator0, r0Numerator, Q]
    have cQ0 : MvPowerSeries.constantCoeff Q = 0 := by simp [Q]
    have cZ0 : MvPowerSeries.constantCoeff Z = 0 := by simp [Z]
    have hne : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro h
      have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h
      simp at this
    have qq : MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1) Q = 1 := by
      simp [Q, MvPowerSeries.coeff_X]
    have qz : MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) Q = 0 := by
      simp [Q, MvPowerSeries.coeff_X, hne]
    have zq : MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1) Z = 0 := by
      simp [Z, MvPowerSeries.coeff_X, hne.symm]
    have zz : MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) Z = 1 := by
      simp [Z, MvPowerSeries.coeff_X]
    simp only [mul_assoc, map_add, map_sub, B5_222365_L, c0, map_mul, dZQ, dQQ, nZQ, nQQ, cQ0,
      cZ0, qq, qz, zq, zz, map_ofNat] at hZ hQ
    ring_nf at hZ hQ
    linarith
  · have h2 : (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) := by norm_num
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := by simp
    constructor
    · unfold badDenominatorSeries
      rw [h2, PowerSeries.order_eq_nat]
      refine ⟨?_, ?_⟩
      · simp [PowerSeries.coeff_X_pow_mul']
      · intro i hi
        interval_cases i <;> simp [PowerSeries.coeff_X_pow_mul']
    · unfold goodDenominatorSeries
      rw [h0, PowerSeries.order_eq_nat]
      refine ⟨?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      simp
