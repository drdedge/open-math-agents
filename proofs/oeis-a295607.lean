import OMAStatements.S_oeis_a295607

open OMA.S_oeis_a295607

private def powMod (a : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | e + 1, m => (a * powMod a e m) % m

private lemma powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  induction e with
  | zero => simp [powMod]
  | succ e ih =>
    simp only [powMod, ih, pow_succ']
    rw [Nat.mul_mod_mod]

private def coverArr : Array ℕ :=
  #[241, 7, 5, 9, 7, 109, 5, 7, 433, 9, 5, 13, 17, 7, 5, 9, 7, 37,
    5, 7, 17, 9, 5, 13, 241, 7, 5, 9, 7, 73, 5, 7, 19, 9, 5, 13,
    17, 7, 5, 9, 7, 109, 5, 7, 17, 9, 5, 13, 241, 7, 5, 9, 7, 37,
    5, 7, 73, 9, 5, 13, 17, 7, 5, 9, 7, 73, 5, 7, 17, 9, 5, 13]

private def coverQ (r : Fin 72) : ℕ := coverArr[r.val]!

private lemma cover_ok : ∀ r : Fin 72,
    let q := coverQ r
    stride % q = 0 ∧
    powMod 2 72 q = 1 ∧
    (powMod 2 r.val q + start % q) % q = 0 ∧
    powMod 2 ((powMod 2 (3 + (r.val + 69) % 6) 72 + (start - 1) % 72) % 72) q ≠ 1 := by
  decide +kernel

private lemma two_pow_mod_periodic {q : ℕ} (h72 : 2 ^ 72 % q = 1) (k : ℕ) :
    2 ^ k % q = 2 ^ (k % 72) % q := by
  have hdiv : k = 72 * (k / 72) + k % 72 := (Nat.div_add_mod k 72).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h72, one_pow]
  by_cases hq1 : q = 1
  · subst hq1; simp at h72
  · by_cases hq0 : q = 0
    · subst hq0; simp at h72
    · have h1m : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1m, one_mul, Nat.mod_mod]

private lemma two_pow_mod72_ge3 (k : ℕ) (hk : 3 ≤ k) :
    2 ^ k % 72 = 2 ^ (3 + (k - 3) % 6) % 72 := by
  have hk_split : k = 3 + (k - 3) := by omega
  have hmod6 : ∀ m : ℕ, 2 ^ (3 + m) % 72 = 2 ^ (3 + m % 6) % 72 := by
    intro m
    have hdiv : m = 6 * (m / 6) + m % 6 := (Nat.div_add_mod m 6).symm
    have h9 : 2 ^ (6 * (m / 6)) % 9 = 1 := by
      rw [pow_mul, Nat.pow_mod]
      have h64 : 2 ^ 6 % 9 = 1 := by decide
      rw [h64, one_pow]
      rfl
    have hstep : 2 ^ (3 + m) % 72 = (8 * (2 ^ (6 * (m / 6)) * 2 ^ (m % 6))) % 72 := by
      conv_lhs => rw [hdiv]
      rw [show 3 + (6 * (m / 6) + m % 6) = 3 + (6 * (m / 6) + m % 6) by rfl,
        pow_add, pow_add]
      rfl
    rw [hstep]
    have hmod_mul : ∀ x : ℕ, (8 * x) % 72 = 8 * (x % 9) := fun x => by
      have := Nat.mul_mod_mul_left 8 x 9
      simpa using this
    rw [hmod_mul, Nat.mul_mod, h9, one_mul, Nat.mod_mod]
    have hrhs : 2 ^ (3 + m % 6) = 8 * 2 ^ (m % 6) := by rw [pow_add]; rfl
    rw [hrhs, hmod_mul]
  conv_lhs => rw [hk_split]
  exact hmod6 (k - 3)

theorem OMA.solution : type_of% @OMA.S_oeis_a295607.main := by
  have hmain : ∀ i : ℕ, Odd (start + stride * i) ∧
      ∀ n : ℕ, BaseTwoPseudoprime n → offset n ≠ start + stride * i := by
    intro i
    refine ⟨?_, ?_⟩
    · refine ⟨(start - 1) / 2 + (stride / 2) * i, ?_⟩
      unfold start stride
      omega
    · intro n hn hoff
      rcases hn with ⟨hn1, _, hcong⟩
      set k := Nat.log 2 n
      have hle : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hlt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) n
      have hn_eq : n = 2 ^ k + (start + stride * i) := by
        unfold offset at hoff
        change n - 2 ^ k = start + stride * i at hoff
        omega
      have hk3 : 3 ≤ k := by
        by_contra hlt3
        have hk2 : k ≤ 2 := by omega
        have hpow8 : 2 ^ (k + 1) ≤ 8 := by
          calc 2 ^ (k + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
            _ = 8 := rfl
        unfold start at hn_eq
        omega
      let r : Fin 72 := ⟨k % 72, Nat.mod_lt k (by omega)⟩
      obtain ⟨hstr_q, hpow72, hdiv_q, hnot1⟩ := cover_ok r
      set q := coverQ r
      rw [powMod_eq] at hpow72 hdiv_q hnot1
      rw [powMod_eq] at hnot1
      have hq_dvd_n : q ∣ n := by
        rw [Nat.dvd_iff_mod_eq_zero, hn_eq, Nat.add_mod, two_pow_mod_periodic hpow72 k]
        have hstr_mod : (start + stride * i) % q = start % q := by
          rw [Nat.add_mod, Nat.mul_mod, hstr_q, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod]
        rw [hstr_mod]
        exact hdiv_q
      have hcong_q : 2 ^ (n - 1) % q = 1 % q := hcong.of_dvd hq_dvd_n
      have hq_gt1 : 1 < q := by
        by_contra hle1
        have hq_cases : q = 0 ∨ q = 1 := by omega
        rcases hq_cases with hq0 | hq1
        · rw [hq0] at hpow72; simp at hpow72
        · rw [hq1] at hpow72; simp at hpow72
      have h1_mod_q : 1 % q = 1 := Nat.mod_eq_of_lt hq_gt1
      rw [h1_mod_q] at hcong_q
      have hstr72 : stride % 72 = 0 := by unfold stride; decide
      have hnm1_eq : n - 1 = 2 ^ k + (start - 1) + stride * i := by
        unfold start at hn_eq ⊢
        omega
      have hnm1_mod72 : (n - 1) % 72 = (2 ^ (3 + (r.val + 69) % 6) % 72 + (start - 1) % 72) % 72 := by
        rw [hnm1_eq, Nat.add_mod, Nat.mul_mod, hstr72, zero_mul, Nat.zero_mod, add_zero,
          Nat.mod_mod, Nat.add_mod, two_pow_mod72_ge3 k hk3]
        have hmod6_eq : (k - 3) % 6 = (r.val + 69) % 6 := by
          dsimp only [r]
          omega
        rw [hmod6_eq]
      rw [two_pow_mod_periodic hpow72 (n - 1), hnm1_mod72] at hcong_q
      exact hnot1 hcong_q
  refine ⟨hmain, ?_⟩
  refine Set.infinite_of_injective_forall_mem (f := fun i : ℕ => start + stride * i) ?_ ?_
  · intro i j hij
    dsimp only at hij
    have hpos : 0 < stride := by unfold stride; omega
    have hmul : stride * i = stride * j := by omega
    exact Nat.eq_of_mul_eq_mul_left hpos hmul
  · intro i
    have h1 := hmain i
    refine ⟨?_, h1.1, h1.2⟩
    unfold start; omega
