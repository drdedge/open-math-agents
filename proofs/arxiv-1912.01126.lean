import OMAStatements.S_arxiv_1912_01126

open OMA.S_arxiv_1912_01126 PowerSeries

private lemma catalanSeries_eq (K : Type*) [Field K] :
    X * (OMA.S_arxiv_1912_01126.catalanSeries K) ^ 2 + 1 =
      OMA.S_arxiv_1912_01126.catalanSeries K := by
  ext n
  cases n with
  | zero =>
    simp [OMA.S_arxiv_1912_01126.catalanSeries]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, coeff_one]
    simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, sq, coeff_mul,
      OMA.S_arxiv_1912_01126.catalanSeries, coeff_mk]
    rw [catalan_succ', Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_mul]

private lemma coeff_X_sq_mul {K : Type*} [Semiring K] (f : PowerSeries K) :
    (PowerSeries.coeff 0 (X ^ 2 * f) = 0) ∧
    (PowerSeries.coeff 1 (X ^ 2 * f) = 0) ∧
    (∀ n : ℕ, PowerSeries.coeff (n + 2) (X ^ 2 * f) = PowerSeries.coeff n f) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sq, mul_assoc]; simp
  · rw [sq, mul_assoc, coeff_succ_X_mul]; simp
  · intro n
    rw [sq, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul]

private lemma coeff_X_pow_mul_lt {K : Type*} [Semiring K] (f : PowerSeries K) :
    ∀ k n : ℕ, n < k → PowerSeries.coeff n (X ^ k * f) = 0 := by
  intro k
  induction k with
  | zero => intro n hn; omega
  | succ k ih =>
    intro n hn
    rw [pow_succ', mul_assoc]
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_succ_X_mul]
      exact ih n (by omega)

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_01126.main := by
  intro K _ a b c d t ht00 ht10 hzero hrec
  set D : PowerSeries K := den a c
  set A : PowerSeries K := arg a b c d
  set G : PowerSeries K := rG a b c d
  set F : PowerSeries K := rF a b c d
  have hD0 : constantCoeff D = 1 := by simp [D, den]
  have hDinv : D * D⁻¹ = 1 := PowerSeries.mul_inv_cancel D (by rw [hD0]; exact one_ne_zero)
  have hD2inv : (D ^ 2)⁻¹ = D⁻¹ * D⁻¹ := by rw [sq, PowerSeries.mul_inv_rev]
  have hA0 : constantCoeff A = 0 := by simp [A, arg]
  have hA_subst : HasSubst A := HasSubst.of_constantCoeff_zero' hA0
  set S : PowerSeries K := (catalanSeries K).subst A
  have hS_eq : A * S ^ 2 + 1 = S := by
    have h1 := congrArg (PowerSeries.subst A) (catalanSeries_eq K)
    rw [PowerSeries.subst_add hA_subst, PowerSeries.subst_mul hA_subst,
      PowerSeries.subst_pow hA_subst, PowerSeries.subst_X hA_subst] at h1
    have h1_one : (1 : PowerSeries K).subst A = 1 := by
      simpa using PowerSeries.subst_C (a := A) (1 : K)
    rw [h1_one] at h1
    exact h1
  have hG_def : G = (1 + X) * D⁻¹ * S := rfl
  have hG_quad : X ^ 2 * (C b + C d * X) * G ^ 2 + (1 + X) = D * G := by
    have hmul := congrArg (fun u => (1 + X) * D⁻¹ * u) hS_eq
    have hLHS : (1 + X) * D⁻¹ * (A * S ^ 2 + 1) =
        X ^ 2 * (C b + C d * X) * D⁻¹ * G ^ 2 + (1 + X) * D⁻¹ := by
      rw [hG_def]
      have hA_eq : A = X ^ 2 * (1 + X) * (C b + C d * X) * (D⁻¹ * D⁻¹) := by
        simp only [A, arg, D, hD2inv]
      rw [hA_eq]
      ring
    rw [hLHS, ← hG_def] at hmul
    have hmulD := congrArg (fun u => D * u) hmul
    have hL2 : D * (X ^ 2 * (C b + C d * X) * D⁻¹ * G ^ 2 + (1 + X) * D⁻¹) =
        X ^ 2 * (C b + C d * X) * G ^ 2 + (1 + X) := by
      calc
        D * (X ^ 2 * (C b + C d * X) * D⁻¹ * G ^ 2 + (1 + X) * D⁻¹)
            = (D * D⁻¹) * (X ^ 2 * (C b + C d * X) * G ^ 2 + (1 + X)) := by ring
        _ = X ^ 2 * (C b + C d * X) * G ^ 2 + (1 + X) := by rw [hDinv, one_mul]
    rw [hL2] at hmulD
    exact hmulD
  have hG_eq : G = 1 + X + C a * X * G + C c * X ^ 2 * G +
      C b * X ^ 2 * G ^ 2 + C d * X ^ 3 * G ^ 2 := by
    have hDG : D * G = G - C a * X * G - C c * X ^ 2 * G := by
      simp only [D, den]; ring
    rw [hDG] at hG_quad
    linear_combination -hG_quad
  let P : ℕ → PowerSeries K := fun k => G * F ^ k
  have hP_succ : ∀ k : ℕ, P (k + 1) = X * G * P k := by
    intro k
    simp only [P, F, rF]
    rw [pow_succ']
    ring
  have hP_Xpow : ∀ k : ℕ, P k = X ^ k * G ^ (k + 1) := by
    intro k
    simp only [P, F, rF, mul_pow]
    rw [pow_succ']
    ring
  have hP0_eq : P 0 = 1 + X + C a * X * P 0 + C b * X * P 1 +
      C c * X ^ 2 * P 0 + C d * X ^ 2 * P 1 := by
    have h0 : P 0 = G := by simp [P]
    have h1 : P 1 = X * G ^ 2 := by simp [P, F, rF, sq]; ring
    rw [h0, h1]
    calc
      G = 1 + X + C a * X * G + C c * X ^ 2 * G +
          C b * X ^ 2 * G ^ 2 + C d * X ^ 3 * G ^ 2 := hG_eq
      _ = 1 + X + C a * X * G + C b * X * (X * G ^ 2) +
          C c * X ^ 2 * G + C d * X ^ 2 * (X * G ^ 2) := by ring
  have hPsucc_eq : ∀ k : ℕ, P (k + 1) =
      X * P k + C a * X * P (k + 1) + C b * X * P (k + 2) +
      X ^ 2 * P k + C c * X ^ 2 * P (k + 1) + C d * X ^ 2 * P (k + 2) := by
    intro k
    have h2 : P (k + 2) = X * G * P (k + 1) := hP_succ (k + 1)
    have hmul := congrArg (fun u => u * F ^ (k + 1)) hG_eq
    have hL : G * F ^ (k + 1) = P (k + 1) := rfl
    have hF1 : F ^ (k + 1) = X * P k := by
      simp only [P, F, rF, pow_succ']; ring
    have hGF : G * F ^ (k + 1) = P (k + 1) := rfl
    have hG2F : X * G ^ 2 * F ^ (k + 1) = P (k + 2) := by
      rw [h2, ← hGF]; ring
    rw [hL] at hmul
    calc
      P (k + 1) = (1 + X + C a * X * G + C c * X ^ 2 * G +
          C b * X ^ 2 * G ^ 2 + C d * X ^ 3 * G ^ 2) * F ^ (k + 1) := hmul
      _ = (1 + X) * F ^ (k + 1) + C a * X * (G * F ^ (k + 1)) +
          C c * X ^ 2 * (G * F ^ (k + 1)) +
          C b * X * (X * G ^ 2 * F ^ (k + 1)) +
          C d * X ^ 2 * (X * G ^ 2 * F ^ (k + 1)) := by ring
      _ = (1 + X) * (X * P k) + C a * X * P (k + 1) +
          C c * X ^ 2 * P (k + 1) +
          C b * X * P (k + 2) + C d * X ^ 2 * P (k + 2) := by
            rw [hG2F, hGF, hF1]
      _ = X * P k + C a * X * P (k + 1) + C b * X * P (k + 2) +
          X ^ 2 * P k + C c * X ^ 2 * P (k + 1) + C d * X ^ 2 * P (k + 2) := by ring
  have hP_lt : ∀ n k : ℕ, n < k → PowerSeries.coeff n (P k) = 0 := by
    intro n k hnk
    rw [hP_Xpow]
    exact coeff_X_pow_mul_lt (G ^ (k + 1)) k n hnk
  have hP0_0 : PowerSeries.coeff 0 (P 0) = 1 := by
    rw [hP0_eq]
    have hx2_0 := (coeff_X_sq_mul (P 0)).1
    have hx2_1 := (coeff_X_sq_mul (P 1)).1
    simp only [map_add, coeff_one, ↓reduceIte, coeff_zero_X, mul_assoc, coeff_C_mul,
      coeff_zero_X_mul, hx2_0, hx2_1, mul_zero, add_zero]
  have hP0_1 : PowerSeries.coeff 1 (P 0) = a + 1 := by
    rw [hP0_eq]
    have hx2_0 := (coeff_X_sq_mul (P 0)).2.1
    have hx2_1 := (coeff_X_sq_mul (P 1)).2.1
    have hP1_0 : PowerSeries.coeff 0 (P 1) = 0 := hP_lt 0 1 (by omega)
    simp only [map_add, coeff_one, one_ne_zero, ↓reduceIte, coeff_X, mul_assoc, coeff_C_mul,
      coeff_succ_X_mul, hx2_0, hx2_1, hP0_0, hP1_0]
    ring
  -- Main induction on n
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k
    change t (n : ℤ) (k : ℤ) = PowerSeries.coeff n (P k)
    rcases lt_or_ge n k with hnk | hkn
    · rw [hP_lt n k hnk]
      exact hzero (n : ℤ) (k : ℤ) (Or.inr (by omega))
    · rcases n with _ | _ | m
      · have hk0 : k = 0 := by omega
        subst hk0
        rw [Nat.cast_zero, ht00, hP0_0]
      · rcases k with _ | k
        · rw [Nat.cast_one, Nat.cast_zero, ht10, hP0_1]
        · have hk0 : k = 0 := by omega
          subst hk0
          have h11 := hrec 1 1 (by omega) (by omega) (by decide)
          have hz1 : t 0 2 = 0 := hzero 0 2 (Or.inr (by omega))
          have hz2 : t (-1) 0 = 0 := hzero (-1) 0 (Or.inr (by omega))
          have hz3 : t (-1) 1 = 0 := hzero (-1) 1 (Or.inr (by omega))
          have hz4 : t (-1) 2 = 0 := hzero (-1) 2 (Or.inr (by omega))
          have hz5 : t 0 1 = 0 := hzero 0 1 (Or.inr (by omega))
          norm_num at h11
          rw [ht00, hz1, hz2, hz3, hz4, hz5] at h11
          have hP1_1 : PowerSeries.coeff 1 (P 1) = 1 := by
            rw [hPsucc_eq 0]
            have hx2_0 := (coeff_X_sq_mul (P 0)).2.1
            have hx2_1 := (coeff_X_sq_mul (P 1)).2.1
            have hx2_2 := (coeff_X_sq_mul (P 2)).2.1
            have hP1_0 := hP_lt 0 1 (by omega)
            have hP2_0 := hP_lt 0 2 (by omega)
            simp only [map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
              hx2_0, hx2_1, hx2_2, hP0_0, hP1_0, hP2_0]
            ring
          rw [Nat.cast_one, h11, hP1_1]
          ring
      · -- n = m + 2
        have hrec_n := hrec ((m + 2 : ℕ) : ℤ) (k : ℤ) (by omega) (by omega) (by
          intro hpair
          have := congrArg Prod.fst hpair
          omega)
        have hm1 : ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
        have hm2 : ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) := by push_cast; ring
        rw [hm1, hm2] at hrec_n
        rcases k with _ | j
        · rw [Nat.cast_zero] at hrec_n ⊢
          have hz1 : t ((m + 1 : ℕ) : ℤ) (-1) = 0 := hzero _ _ (Or.inl (by omega))
          have hz2 : t (m : ℤ) (-1) = 0 := hzero _ _ (Or.inl (by omega))
          have h01 : (0 : ℤ) - 1 = -1 := rfl
          have h0p1 : (0 : ℤ) + 1 = ((1 : ℕ) : ℤ) := rfl
          rw [h01, h0p1, hz1, hz2] at hrec_n
          have hih0 : ∀ r < m + 2, t (r : ℤ) 0 = PowerSeries.coeff r (P 0) := fun r hr => by
            have h := ih r hr 0
            rw [Nat.cast_zero] at h
            exact h
          have hih1 : ∀ r < m + 2, t (r : ℤ) ((1 : ℕ) : ℤ) = PowerSeries.coeff r (P 1) :=
            fun r hr => ih r hr 1
          rw [hrec_n, hih0 (m + 1) (by omega), hih1 (m + 1) (by omega),
            hih0 m (by omega), hih1 m (by omega)]
          conv_rhs => rw [hP0_eq]
          have hx2_0 := (coeff_X_sq_mul (P 0)).2.2 m
          have hx2_1 := (coeff_X_sq_mul (P 1)).2.2 m
          have h1c : PowerSeries.coeff (m + 2) (1 : PowerSeries K) = 0 := by
            simp [coeff_one]
          have hXc : PowerSeries.coeff (m + 2) (X : PowerSeries K) = 0 := by
            simp [coeff_X]
          simp only [map_add, h1c, hXc, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
            hx2_0, hx2_1]
          ring
        · have hj1 : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by push_cast; ring
          have hj2 : ((j + 1 : ℕ) : ℤ) + 1 = ((j + 2 : ℕ) : ℤ) := by push_cast; ring
          rw [hj1, hj2] at hrec_n
          have hihP : ∀ r < m + 2, ∀ s : ℕ, t (r : ℤ) (s : ℤ) = PowerSeries.coeff r (P s) :=
            fun r hr s => ih r hr s
          rw [hrec_n, hihP (m + 1) (by omega) j, hihP (m + 1) (by omega) (j + 1),
            hihP (m + 1) (by omega) (j + 2), hihP m (by omega) j,
            hihP m (by omega) (j + 1), hihP m (by omega) (j + 2)]
          conv_rhs => rw [hPsucc_eq j]
          have hx2_j := (coeff_X_sq_mul (P j)).2.2 m
          have hx2_j1 := (coeff_X_sq_mul (P (j + 1))).2.2 m
          have hx2_j2 := (coeff_X_sq_mul (P (j + 2))).2.2 m
          simp only [map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
            hx2_j, hx2_j1, hx2_j2]
