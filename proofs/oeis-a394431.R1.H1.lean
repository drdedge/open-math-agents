import OMAReductions.R_oeis_a394431_R1

open OMA.S_oeis_a394431

private lemma ds_le_self (c : ℕ) (hc : 1 < c) : ∀ x : ℕ, ds c x ≤ x := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp [ds]
    · unfold ds
      rw [Nat.digits_def' hc hx, List.sum_cons]
      have hdiv : x / c < x := Nat.div_lt_self hx hc
      have hih : ds c (x / c) ≤ x / c := ih (x / c) hdiv
      unfold ds at hih
      have hmod : x = x % c + c * (x / c) := (Nat.mod_add_div x c).symm
      have hmul : x / c ≤ c * (x / c) := Nat.le_mul_of_pos_left _ (by omega)
      omega

private lemma ds_two_lt : ∀ m : ℕ, 9 ≤ m → 2 * ds 2 m < m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm18 : m < 18
    · interval_cases m <;> decide
    · unfold ds
      rw [Nat.digits_def' (by omega : 1 < 2) (by omega : 0 < m), List.sum_cons]
      have hih : 2 * ds 2 (m / 2) < m / 2 := ih (m / 2) (by omega) (by omega)
      unfold ds at hih
      omega

private lemma ds_one_digit (b n : ℕ) (hb : 1 < b) (hbn : b ≤ n) (hlt : n < 2 * b) :
    ds b n = n - b + 1 := by
  unfold ds
  rw [Nat.digits_def' hb (by omega : 0 < n)]
  have hdiv : n / b = 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have hmod : n % b = n - b := by
    have := Nat.div_add_mod n b
    rw [hdiv, mul_one] at this
    omega
  rw [hdiv, hmod, Nat.digits_def' hb (by omega : 0 < 1)]
  have h1 : 1 % b = 1 := Nat.mod_eq_of_lt hb
  have h2 : 1 / b = 0 := Nat.div_eq_of_lt hb
  rw [h1, h2, Nat.digits_zero]
  simp

private lemma ds_lt_best (n c : ℕ) (hn : 8 < n) (hc1 : 1 < c) (hcn : c < n) (hne : c ≠ n / 2 + 1) :
    ds c n < ds (n / 2 + 1) n := by
  set b := n / 2 + 1
  have hb_ds : ds b n = n - b + 1 := ds_one_digit b n (by omega) (by omega) (by omega)
  rw [hb_ds]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- c ≤ n / 2: show 2 * ds c n < n
    have h2 : 2 * ds c n < n := by
      by_cases hc2 : c = 2
      · subst hc2; exact ds_two_lt n (by omega)
      · have hc3 : 3 ≤ c := by omega
        unfold ds
        rw [Nat.digits_def' hc1 (by omega : 0 < n), List.sum_cons]
        have hle : (Nat.digits c (n / c)).sum ≤ n / c := ds_le_self c hc1 (n / c)
        set q := n / c
        set r := n % c
        have hqr : n = c * q + r := (Nat.div_add_mod n c).symm
        have hr_lt : r < c := Nat.mod_lt n (by omega)
        have hq2 : 2 ≤ q := by
          have : 2 * c ≤ n := by omega
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
        by_cases hc3eq : c = 3
        · subst hc3eq
          have hq3 : 3 ≤ q := by
            have : 3 * 3 ≤ n := by omega
            exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
          omega
        · have hc4 : 4 ≤ c := by omega
          nlinarith
    omega
  · -- b < c < n
    have hc_ds : ds c n = n - c + 1 := ds_one_digit c n hc1 (by omega) (by omega)
    rw [hc_ds]
    omega

theorem OMA.solution : OMA.R_oeis_a394431_R1.H1 := by
  intro n hn
  refine ⟨by omega, by omega, fun c hc1 hcn => ?_⟩
  by_cases h : c = n / 2 + 1
  · rw [h]
  · exact le_of_lt (ds_lt_best n c hn hc1 hcn h)
