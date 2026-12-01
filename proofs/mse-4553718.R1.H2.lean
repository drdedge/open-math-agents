import OMAReductions.R_mse_4553718_R1

open OMA.S_mse_4553718

private lemma outShuffle_lt {n i : ℕ} (hi : i < 2 * n - 1) : outShuffle n i < 2 * n - 1 := by
  unfold outShuffle
  split_ifs <;> omega

private lemma outShuffle_zmod {n i : ℕ} (hi : i < 2 * n - 1) :
    ((outShuffle n i : ℕ) : ZMod (2 * n - 1)) = (2 : ZMod (2 * n - 1)) * (i : ZMod (2 * n - 1)) := by
  unfold outShuffle
  by_cases h : i < n
  · rw [if_pos h]; push_cast; rfl
  · rw [if_neg h]
    have hadd : (2 * (i - n) + 1) + (2 * n - 1) = 2 * i := by omega
    have hcast : ((2 * (i - n) + 1 : ℕ) : ZMod (2 * n - 1)) + ((2 * n - 1 : ℕ) : ZMod (2 * n - 1)) =
        ((2 * i : ℕ) : ZMod (2 * n - 1)) := by rw [← Nat.cast_add, hadd]
    rw [ZMod.natCast_self, add_zero] at hcast
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hcast

private lemma iter_outShuffle_lt (n : ℕ) : ∀ k i, i < 2 * n - 1 → (outShuffle n)^[k] i < 2 * n - 1 := by
  intro k
  induction k with
  | zero => intro i hi; simpa using hi
  | succ k ih =>
    intro i hi
    rw [Function.iterate_succ_apply']
    exact outShuffle_lt (ih i hi)

private lemma iter_outShuffle_zmod (n : ℕ) : ∀ k i, i < 2 * n - 1 →
    (((outShuffle n)^[k] i : ℕ) : ZMod (2 * n - 1)) =
      (2 : ZMod (2 * n - 1)) ^ k * (i : ZMod (2 * n - 1)) := by
  intro k
  induction k with
  | zero => intro i _; simp
  | succ k ih =>
    intro i hi
    rw [Function.iterate_succ_apply', outShuffle_zmod (iter_outShuffle_lt n k i hi), ih i hi,
      pow_succ', mul_assoc]

theorem OMA.solution : OMA.R_mse_4553718_R1.H2 := by
  intro n hn k hk
  rcases hk with ⟨hkpos, hret⟩
  rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | hn2
  · have h1 : orderOf (2 : ZMod (2 * 1 - 1)) = 1 := by
      rw [show 2 * 1 - 1 = 1 by rfl, orderOf_eq_one_iff]
      exact Subsingleton.elim _ _
    omega
  · set m := 2 * n - 1
    have hm_gt1 : 1 < m := by omega
    haveI : NeZero m := ⟨by omega⟩
    let a : ℕ := ((2 : ZMod m) ^ k).val
    have ha_lt : a < m := ZMod.val_lt _
    have ha_ne0 : a ≠ 0 := by
      intro h0
      have hpow0 : (2 : ZMod m) ^ k = 0 := by
        have := congrArg (fun x : ℕ => (x : ZMod m)) h0
        simpa [a] using this
      have hcop : Nat.Coprime 2 m := by
        rw [Nat.coprime_two_left]; exact ⟨n - 1, by omega⟩
      have hunit : IsUnit ((2 : ZMod m) ^ k) := ((ZMod.isUnit_iff_coprime 2 m).mpr hcop).pow k
      rw [hpow0] at hunit
      haveI : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
      exact not_isUnit_zero hunit
    have hmod_lt : ∀ i : ℕ, i < n → (a * i) % m < n := by
      intro i hi
      have hilt : i < m := by omega
      have hlt' : (outShuffle n)^[k] i < m := iter_outShuffle_lt n k i hilt
      have hz := iter_outShuffle_zmod n k i hilt
      have ha_cast : (a : ZMod m) = (2 : ZMod m) ^ k := ZMod.natCast_zmod_val _
      rw [← ha_cast] at hz
      have hval := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt hlt'] at hval
      have hrhs : (((a : ZMod m) * (i : ZMod m)).val) = (a * i) % m := by
        rw [← Nat.cast_mul, ZMod.val_natCast]
      rw [hrhs] at hval
      rw [← hval]
      exact (hret i (by omega)).mpr hi
    have ha_eq1 : a = 1 := by
      by_contra hne1
      have ha_ge2 : 2 ≤ a := by omega
      by_cases han : n ≤ a
      · have h1 := hmod_lt 1 (by omega)
        rw [mul_one, Nat.mod_eq_of_lt ha_lt] at h1
        omega
      · let i : ℕ := (n + a - 1) / a
        have hi_lt : i < n := by
          have hmul : n + a - 1 < a * n := by
            have hle : n + a ≤ a * n := by nlinarith
            omega
          exact Nat.div_lt_of_lt_mul hmul
        have h1 := hmod_lt i hi_lt
        have hai_ge : n ≤ a * i := by
          have hdiv := Nat.div_add_mod (n + a - 1) a
          have hmod := Nat.mod_lt (n + a - 1) (by omega : 0 < a)
          dsimp only [i]
          omega
        have hai_lt : a * i < m := by
          have hle : a * i ≤ n + a - 1 := Nat.mul_div_le (n + a - 1) a
          omega
        rw [Nat.mod_eq_of_lt hai_lt] at h1
        omega
    have hpow1 : (2 : ZMod m) ^ k = 1 := by
      have ha_cast : (a : ZMod m) = (2 : ZMod m) ^ k := ZMod.natCast_zmod_val _
      rw [ha_eq1, Nat.cast_one] at ha_cast
      exact ha_cast.symm
    have hdvd : orderOf (2 : ZMod m) ∣ k := orderOf_dvd_of_pow_eq_one hpow1
    exact Nat.le_of_dvd hkpos hdvd
