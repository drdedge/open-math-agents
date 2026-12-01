import OMAReductions.R_mo_347914_R1

open scoped NumberTheorySymbols

theorem OMA.solution : OMA.R_mo_347914_R1.H1 := by
  intro m hm hm2 q _hq h2q
  rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
  · refine ⟨fun _ => 1, fun _ => one_ne_zero, ?_⟩
    rw [Set.infinite_iff_exists_gt]
    intro N
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max (N + 1) (q 0 + 1))
    refine ⟨p, ⟨hp_prime, fun n hdvd => ?_⟩, by omega⟩
    rw [Fin.sum_univ_one, one_mul] at hdvd
    have hdvdN : p ∣ q 0 ^ n := by
      have : (p : ℤ) ∣ ((q 0 ^ n : ℕ) : ℤ) := by simpa using hdvd
      exact Int.natCast_dvd_natCast.mp this
    have hpq : p ∣ q 0 := hp_prime.dvd_of_dvd_pow hdvdN
    have hle : p ≤ q 0 := Nat.le_of_dvd (by have := h2q 0; omega) hpq
    omega
  · set q₀ := q 0
    set q₁ := q 1
    have hq₀ : 2 ≤ q₀ := h2q 0
    have hq₁ : 2 ≤ q₁ := h2q 1
    set Q := q₀ * q₁
    have hQ : 4 ≤ Q := Nat.mul_le_mul hq₀ hq₁
    set ℓ := 4 * Q - 1
    have hℓ_ge : 15 ≤ ℓ := by omega
    have hℓ_mod4 : ℓ % 4 = 3 := by omega
    have hℓ_odd : Odd ℓ := ⟨2 * Q - 1, by omega⟩
    let A : Fin 2 → ℤ := fun i => if i = 0 then 1 else -(ℓ : ℤ)
    refine ⟨A, ?_, ?_⟩
    · intro i
      fin_cases i
      · simp [A]
      · simp [A]; omega
    · rw [Set.infinite_iff_exists_gt]
      intro N
      set M := 4 * Q * ℓ
      set a := 4 * Q * (ℓ - 2) + 1
      have hM_ne : M ≠ 0 := by positivity
      have hcop4Q : a.Coprime (4 * Q) := by
        rw [Nat.coprime_comm]
        change (4 * Q).Coprime (4 * Q * (ℓ - 2) + 1)
        rw [Nat.coprime_mul_left_add_right]
        exact Nat.coprime_one_right _
      have ha_add1 : a + 1 = ℓ * (ℓ - 1) := by
        have h4Q : 4 * Q = ℓ + 1 := by omega
        have h1 : a + 1 = (ℓ + 1) * (ℓ - 2) + 2 := by
          dsimp only [a]; rw [h4Q]
        have h2 : (ℓ + 1) * (ℓ - 2) + 2 = ℓ * (ℓ - 1) := by
          zify [show 2 ≤ ℓ by omega, show 1 ≤ ℓ by omega]
          ring
        omega
      have hcopℓ : a.Coprime ℓ := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have h1 : Nat.gcd a ℓ ∣ a := Nat.gcd_dvd_left a ℓ
        have h2 : Nat.gcd a ℓ ∣ ℓ := Nat.gcd_dvd_right a ℓ
        have h3 : Nat.gcd a ℓ ∣ a + 1 := by
          rw [ha_add1]; exact dvd_mul_of_dvd_left h2 _
        have h4 : Nat.gcd a ℓ ∣ 1 := (Nat.dvd_add_right h1).mp h3
        exact Nat.eq_one_of_dvd_one h4
      have hcopM : a.Coprime M := hcop4Q.mul_right hcopℓ
      obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ := Nat.forall_exists_prime_gt_and_modEq N hM_ne hcopM
      refine ⟨p, ⟨hp_prime, fun n hdvd => ?_⟩, hp_gt⟩
      have hp_mod4Q : p % (4 * Q) = 1 := by
        have h1 : p ≡ a [MOD 4 * Q] := hp_mod.of_dvd (dvd_mul_right (4 * Q) ℓ)
        change p % (4 * Q) = a % (4 * Q) at h1
        rw [h1]
        have : a % (4 * Q) = 1 % (4 * Q) := by
          change (4 * Q * (ℓ - 2) + 1) % (4 * Q) = 1 % (4 * Q)
          rw [Nat.mul_add_mod]
        rw [this, Nat.mod_eq_of_lt (by omega)]
      have hp_mod4 : p % 4 = 1 := by
        have h1 : p ≡ 1 [MOD 4 * Q] := by
          change p % (4 * Q) = 1 % (4 * Q)
          rw [hp_mod4Q, Nat.mod_eq_of_lt (by omega)]
        have h2 : p ≡ 1 [MOD 4] := h1.of_dvd (dvd_mul_right 4 Q)
        change p % 4 = 1 % 4 at h2
        simpa using h2
      have hp_odd : Odd p := ⟨p / 2, by omega⟩
      have hp_mod4q0 : p % (4 * q₀) = 1 := by
        have hdiv : 4 * q₀ ∣ 4 * Q := ⟨q₁, by ring⟩
        have h1 : p ≡ 1 [MOD 4 * Q] := by
          change p % (4 * Q) = 1 % (4 * Q)
          rw [hp_mod4Q, Nat.mod_eq_of_lt (by omega)]
        have h2 : p ≡ 1 [MOD 4 * q₀] := h1.of_dvd hdiv
        change p % (4 * q₀) = 1 % (4 * q₀) at h2
        rw [h2, Nat.mod_eq_of_lt (by omega)]
      have hp_mod4q1 : p % (4 * q₁) = 1 := by
        have hdiv : 4 * q₁ ∣ 4 * Q := ⟨q₀, by ring⟩
        have h1 : p ≡ 1 [MOD 4 * Q] := by
          change p % (4 * Q) = 1 % (4 * Q)
          rw [hp_mod4Q, Nat.mod_eq_of_lt (by omega)]
        have h2 : p ≡ 1 [MOD 4 * q₁] := h1.of_dvd hdiv
        change p % (4 * q₁) = 1 % (4 * q₁) at h2
        rw [h2, Nat.mod_eq_of_lt (by omega)]
      have hJq0 : J((q₀ : ℤ) | p) = 1 := by
        rw [jacobiSym.mod_right' q₀ hp_odd, hp_mod4q0, jacobiSym.one_right]
      have hJq1 : J((q₁ : ℤ) | p) = 1 := by
        rw [jacobiSym.mod_right' q₁ hp_odd, hp_mod4q1, jacobiSym.one_right]
      have hJℓ : J((ℓ : ℤ) | p) = -1 := by
        rw [jacobiSym.quadratic_reciprocity_one_mod_four' hℓ_odd hp_mod4]
        have hp_modℓ : (p : ℤ) ≡ (-1 : ℤ) [ZMOD (ℓ : ℤ)] := by
          have h1 : p ≡ a [MOD ℓ] := hp_mod.of_dvd (dvd_mul_left ℓ (4 * Q))
          have h1Z : (p : ℤ) ≡ (a : ℤ) [ZMOD (ℓ : ℤ)] := Int.natCast_modEq_iff.mpr h1
          have h2Z : (a : ℤ) ≡ (-1 : ℤ) [ZMOD (ℓ : ℤ)] := by
            rw [Int.modEq_iff_dvd]
            refine ⟨-((ℓ - 1 : ℕ) : ℤ), ?_⟩
            have hcast : (a : ℤ) + 1 = (ℓ : ℤ) * ((ℓ - 1 : ℕ) : ℤ) := by exact_mod_cast ha_add1
            linarith
          exact h1Z.trans h2Z
        rw [jacobiSym.mod_left (p : ℤ) ℓ, hp_modℓ, ← jacobiSym.mod_left (-1 : ℤ) ℓ,
          jacobiSym.at_neg_one hℓ_odd]
        simp [ZMod.χ₄_nat_three_mod_four hℓ_mod4]
      rw [Fin.sum_univ_two] at hdvd
      simp only [A, ↓reduceIte, one_mul, Fin.one_eq_zero_iff, Nat.succ_ne_self, neg_mul] at hdvd
      have hcong : ((q₀ : ℤ) ^ n) ≡ (ℓ : ℤ) * (q₁ : ℤ) ^ n [ZMOD (p : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        obtain ⟨k, hk⟩ := hdvd
        exact ⟨-k, by linarith⟩
      have hJeq : J((q₀ : ℤ) ^ n | p) = J((ℓ : ℤ) * (q₁ : ℤ) ^ n | p) := by
        rw [jacobiSym.mod_left ((q₀ : ℤ) ^ n) p, jacobiSym.mod_left ((ℓ : ℤ) * (q₁ : ℤ) ^ n) p]
        exact congrArg (fun x => J(x | p)) hcong
      rw [jacobiSym.pow_left, jacobiSym.mul_left, jacobiSym.pow_left, hJq0, hJq1, hJℓ] at hJeq
      norm_num at hJeq
