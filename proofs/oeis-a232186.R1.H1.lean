import OMAReductions.R_oeis_a232186_R1

private def pTable : Array ℕ :=
  #[0, 0, 0, 2, 3, 2, 5, 3, 3, 2, 7, 5, 7, 3, 3, 2, 3, 2, 5, 7, 3, 2, 19, 2, 11, 7, 3, 2, 19, 2,
    11, 7, 11, 2, 13, 11, 5, 13, 5, 11, 3, 11, 19, 13, 5, 7, 3, 3, 7, 13, 3, 5, 19, 3, 17, 3, 17,
    2, 7, 2, 11, 31, 11, 2, 3, 2, 5, 7, 3, 7, 3, 3, 5, 3, 11, 7, 31, 23, 5, 7, 3, 7, 13, 5, 5, 13,
    5, 2, 13, 2, 11, 3, 17, 11, 7, 2, 5, 37, 5, 2, 61]

private def noDivFrom : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, n, d =>
    if n < d * d then true
    else if n % d == 0 then false
    else noDivFrom fuel n (d + 2)

private def isPrimeFast (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else noDivFrom 600 n 3

private lemma noDivFrom_sound_odd :
    ∀ fuel n d, d % 2 = 1 → noDivFrom fuel n d = true →
      ∀ k, d ≤ k → k % 2 = 1 → k * k ≤ n → ¬ (k ∣ n) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [noDivFrom] at h
  | succ fuel ih =>
    intro n d hdodd h k hdk hkodd hksq hdvd
    unfold noDivFrom at h
    by_cases hlt : n < d * d
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hlt, ↓reduceIte] at h
      by_cases hmod : (n % d == 0) = true
      · simp [hmod] at h
      · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hkeq : k = d
        · subst hkeq
          have : n % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
          simp [this] at hmod
        · exact ih n (d + 2) (by omega) h k (by omega) hkodd hksq hdvd

private lemma isPrimeFast_sound (n : ℕ) (h : isPrimeFast n = true) : n.Prime := by
  unfold isPrimeFast at h
  by_cases hlt2 : n < 2
  · simp [hlt2] at h
  · simp only [hlt2, ↓reduceIte] at h
    by_cases h2 : (n == 2) = true
    · simp only [beq_iff_eq] at h2; subst h2; exact Nat.prime_two
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases heven : (n % 2 == 0) = true
      · simp [heven] at h
      · simp only [heven, Bool.false_eq_true, ↓reduceIte] at h
        rw [Nat.prime_def_lt']
        refine ⟨by omega, fun m hm2 hmn hdvd => ?_⟩
        obtain ⟨r, hr⟩ := hdvd
        have hr_ge2 : 2 ≤ r := by
          by_contra hr1
          rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> omega
        have hmin_le : min m r * min m r ≤ n := by
          rcases le_total m r with hmr | hrm
          · rw [min_eq_left hmr]; calc m * m ≤ m * r := Nat.mul_le_mul_left m hmr
              _ = n := hr.symm
          · rw [min_eq_right hrm]; calc r * r ≤ m * r := Nat.mul_le_mul_right r hrm
              _ = n := hr.symm
        set k := min m r
        have hk_dvd : k ∣ n := by
          rcases le_total m r with hmr | hrm
          · simp only [k, min_eq_left hmr]; exact ⟨r, hr⟩
          · simp only [k, min_eq_right hrm]; exact ⟨m, by rw [hr, mul_comm]⟩
        have hk_ge2 : 2 ≤ k := le_min hm2 hr_ge2
        have hk_odd : k % 2 = 1 := by
          by_contra hke
          have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
          have h2n : 2 ∣ n := dvd_trans h2k hk_dvd
          have : n % 2 = 0 := Nat.mod_eq_zero_of_dvd h2n
          simp [this] at heven
        exact noDivFrom_sound_odd 600 n 3 rfl h k (by omega) hk_odd hmin_le hk_dvd

private def checkAll : Bool :=
  (List.range 101).all fun n =>
    if n ≤ 2 then true
    else
      let p := pTable.getD n 0
      p < n && isPrimeFast p && isPrimeFast (p ^ 3 + n * (n - p) ^ 2)

private lemma checkAll_true : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a232186_R1.H1 := by
  intro n hn1 hn2
  have h := List.all_eq_true.mp checkAll_true n (List.mem_range.mpr (by omega))
  have hnot2 : ¬ (n ≤ 2) := by omega
  simp only [hnot2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  set p := pTable.getD n 0
  refine ⟨p, n - p, by omega, by omega, isPrimeFast_sound p h.1.2, isPrimeFast_sound _ h.2⟩
