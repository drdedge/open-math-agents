import OMAStatements.S_oeis_a270264

open OMA.S_oeis_a270264

private lemma primeAt_prime (n : ℕ) : (primeAt n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime n

private lemma primeAt_strictMono : StrictMono primeAt :=
  Nat.nth_strictMono Nat.infinite_setOf_prime

private lemma gap_pos (i : ℕ) : 0 < gap i := by
  unfold gap
  have h := primeAt_strictMono (show i < i + 1 by omega)
  omega

private lemma gap_even {i : ℕ} (hi : 1 ≤ i) : Even (gap i) := by
  have h0 : primeAt 0 = 2 := by unfold primeAt; exact Nat.nth_prime_zero_eq_two
  have hlt1 : 2 < primeAt i := h0 ▸ primeAt_strictMono (by omega)
  have hlt2 : 2 < primeAt (i + 1) := h0 ▸ primeAt_strictMono (by omega)
  have ho1 : Odd (primeAt i) := (primeAt_prime i).odd_of_ne_two (by omega)
  have ho2 : Odd (primeAt (i + 1)) := (primeAt_prime (i + 1)).odd_of_ne_two (by omega)
  have hlt : primeAt i < primeAt (i + 1) := primeAt_strictMono (Nat.lt_succ_self i)
  rcases ho1 with ⟨a, ha⟩
  rcases ho2 with ⟨b, hb⟩
  unfold gap
  refine ⟨b - a, by omega⟩

private lemma digitSum_pos {m : ℕ} (hm : 0 < m) : 0 < digitSum m := by
  unfold digitSum
  by_contra h0
  push Not at h0
  have hsum0 : (Nat.digits 10 m).sum = 0 := by omega
  have hzero : ∀ d ∈ Nat.digits 10 m, d = 0 := by
    intro d hd
    have hle := List.le_sum_of_mem hd
    omega
  have hne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm.ne'
  have hlast := Nat.getLast_digit_ne_zero 10 hm.ne'
  exact hlast (hzero _ (List.getLast_mem hne))

private lemma digitSum_mul_ten (m : ℕ) : digitSum (10 * m) = digitSum m := by
  cases m with
  | zero => simp [digitSum]
  | succ m =>
    unfold digitSum
    have h1 : 10 * (m + 1) = 0 + 10 * (m + 1) := by ring
    rw [h1, Nat.digits_add 10 (by decide) 0 (m + 1) (by decide) (by simp)]
    simp

private lemma digitSum_pow_ten_mul (t m : ℕ) : digitSum (10 ^ t * m) = digitSum m := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_assoc, digitSum_mul_ten, ih]

private lemma exists_with_digitSum (d : ℕ) (hd : 0 < d) : ∃ m : ℕ, 0 < m ∧ digitSum m = d := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => exact ⟨1, by decide, by decide⟩
    | succ d =>
      obtain ⟨m, hm, hdm⟩ := ih (by omega)
      refine ⟨1 + 10 * m, by omega, ?_⟩
      unfold digitSum
      rw [Nat.digits_add 10 (by decide) 1 m (by decide) (by omega)]
      simp only [List.sum_cons]
      unfold digitSum at hdm
      omega

private lemma a_inj {a : ℕ → ℕ} (ha : IsA270264 a) : Function.Injective a := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij ((ha.2.2 j).1.2.2 i hlt)
  · rfl
  · exact absurd hij.symm ((ha.2.2 i).1.2.2 j hgt)

theorem OMA.solution : type_of% @OMA.S_oeis_a270264.main := by
  intro a ha
  have hinj := a_inj ha
  constructor
  · intro hrange d hd heven B
    obtain ⟨m0, hm0_pos, hm0_ds⟩ := exists_with_digitSum d hd
    have hinf : {i : ℕ | ∃ t : ℕ, a i = 10 ^ t * m0}.Infinite := by
      have hsub_inf : (Set.range (fun t : ℕ => 10 ^ t * m0)).Infinite := by
        refine Set.infinite_range_of_injective fun t1 t2 ht => ?_
        have hpow : (10 : ℕ) ^ t1 = 10 ^ t2 := Nat.eq_of_mul_eq_mul_right hm0_pos ht
        exact Nat.pow_right_injective (by decide : 2 ≤ 10) hpow
      have hmap : ∀ t : ℕ, ∃ i : ℕ, a i = 10 ^ t * m0 := by
        intro t
        have hmem : 10 ^ t * m0 ∈ Set.range a := by
          rw [hrange]
          right
          refine ⟨mul_pos (pow_pos (by decide) t) hm0_pos, ?_⟩
          rw [digitSum_pow_ten_mul, hm0_ds]
          exact heven
        exact hmem
      have hfin_contra : ¬ {i : ℕ | ∃ t : ℕ, a i = 10 ^ t * m0}.Finite := by
        intro hfin
        have hsub : Set.range (fun t : ℕ => 10 ^ t * m0) ⊆ a '' {i : ℕ | ∃ t : ℕ, a i = 10 ^ t * m0} := by
          rintro _ ⟨t, rfl⟩
          obtain ⟨i, hi⟩ := hmap t
          exact ⟨i, ⟨t, hi⟩, hi⟩
        exact hsub_inf ((hfin.image a).subset hsub)
      exact hfin_contra
    obtain ⟨i, ⟨t, hit⟩, hige⟩ := hinf.exists_gt (B + 1)
    refine ⟨i - 1, by omega, ?_⟩
    have hi_spec := (ha.2.2 i).1.2.1
    have hi0 : i ≠ 0 := by omega
    simp only [hi0, ↓reduceIte] at hi_spec
    rw [← hi_spec, hit, digitSum_pow_ten_mul, hm0_ds]
  · intro hPol
    ext m
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨i, rfl⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi2
      · right; rw [ha.1]; exact ⟨by decide, by decide⟩
      · left; exact ha.2.1
      · right
        have hspec := (ha.2.2 i).1
        have hi0 : i ≠ 0 := by omega
        simp only [hi0, ↓reduceIte] at hspec
        exact ⟨hspec.1, hspec.2.1 ▸ gap_even (by omega)⟩
    · rintro (rfl | ⟨hm_pos, hm_even⟩)
      · exact ⟨1, ha.2.1⟩
      · by_contra hmiss
        push Not at hmiss
        set d := digitSum m
        have hd_pos : 0 < d := digitSum_pos hm_pos
        have hinf : {i : ℕ | 1 ≤ i ∧ gap i = d}.Infinite := by
          rw [Set.infinite_iff_exists_gt]
          intro B
          obtain ⟨i, hiB, hig⟩ := hPol d hd_pos hm_even (max (B + 1) 1)
          exact ⟨i, ⟨le_trans (le_max_right _ _) hiB, hig⟩, lt_of_lt_of_le (Nat.lt_succ_self B) (le_trans (le_max_left _ _) hiB)⟩
        have hle : ∀ i ∈ {i : ℕ | 1 ≤ i ∧ gap i = d}, a (i + 1) ≤ m := by
          rintro i ⟨_, hig⟩
          have hmem : m ∈ {x | 0 < x ∧ digitSum x = (if i + 1 = 0 then 2 else gap (i + 1 - 1)) ∧
              ∀ j < i + 1, a j ≠ x} := by
            refine ⟨hm_pos, ?_, fun j _ => hmiss j⟩
            simp [hig, d]
          exact (ha.2.2 (i + 1)).2 hmem
        have hfin_range : (Set.Iic m).Finite := Set.finite_Iic m
        have hsub : (fun i => a (i + 1)) '' {i : ℕ | 1 ≤ i ∧ gap i = d} ⊆ Set.Iic m := by
          rintro _ ⟨i, hi, rfl⟩
          exact hle i hi
        have hinj_shift : Function.Injective (fun i => a (i + 1)) :=
          fun i j h => Nat.succ.inj (hinj h)
        have hinf_img : ((fun i => a (i + 1)) '' {i : ℕ | 1 ≤ i ∧ gap i = d}).Infinite :=
          hinf.image (hinj_shift.injOn)
        exact hinf_img (hfin_range.subset hsub)
