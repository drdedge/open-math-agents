import OMAReductions.R_oeis_a325638_R1

open OMA.S_oeis_a325638

private lemma xor_mod_two_eq_zero {x y : ℕ} (hx : x % 2 = 0) (hy : y % 2 = 0) :
    (x ^^^ y) % 2 = 0 := by
  have h0 : (x ^^^ y).testBit 0 = false := by
    rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero]
    simp [hx, hy]
  rw [Nat.testBit_zero] at h0
  simp only [decide_eq_false_iff_not] at h0
  omega

private lemma cl_mod_two_eq_zero : ∀ (f a b : ℕ), a % 2 = 0 → cl f a b % 2 = 0 := by
  intro f
  induction f with
  | zero => intro _ _ _; rfl
  | succ f ih =>
    intro a b ha
    unfold cl
    refine xor_mod_two_eq_zero ?_ (ih (2 * a) (b / 2) (by omega))
    split_ifs <;> omega

private lemma sum_mod_two_of_all_odd (s : Finset ℕ) (h : ∀ d ∈ s, d % 2 = 1) :
    (∑ d ∈ s, d) % 2 = s.card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have ha1 : a % 2 = 1 := h a (Finset.mem_insert_self a s)
    have hs1 : (∑ d ∈ s, d) % 2 = s.card % 2 :=
      ih fun d hd => h d (Finset.mem_insert_of_mem hd)
    omega

theorem OMA.solution : OMA.R_oeis_a325638_R1.H1 := by
  intro m hm ⟨k, hk⟩ ⟨r, hr⟩
  by_contra hnot_even
  have hm_odd : m % 2 = 1 := by
    rw [Nat.even_iff] at hnot_even
    omega
  have hcl_even : clmul (2 * m) k % 2 = 0 := cl_mod_two_eq_zero k (2 * m) k (by omega)
  have hsig_even : sigma m % 2 = 0 := by rw [← hk]; exact hcl_even
  have hdiv_odd : ∀ d ∈ m.divisors, d % 2 = 1 := by
    intro d hd
    have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
    obtain ⟨q, hq⟩ := hdvd
    by_contra hne
    have hd0 : d % 2 = 0 := by omega
    have hm0 : m % 2 = 0 := by rw [hq, Nat.mul_mod, hd0]; simp
    omega
  have hsig_card : sigma m % 2 = m.divisors.card % 2 :=
    sum_mod_two_of_all_odd m.divisors hdiv_odd
  -- Show m.divisors.card is odd since m = r * r
  have hr_pos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · simp at hr; omega
    · exact hpos
  have hr_mem : r ∈ m.divisors := Nat.mem_divisors.mpr ⟨⟨r, hr⟩, by omega⟩
  let A := m.divisors.filter (fun d => d < r)
  let B := m.divisors.filter (fun d => r < d)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro d hdA hdB
    simp only [A, B, Finset.mem_filter] at hdA hdB
    omega
  have hunion : m.divisors.erase r = A ∪ B := by
    ext d
    simp only [Finset.mem_erase, Finset.mem_union, A, B, Finset.mem_filter]
    constructor
    · rintro ⟨hne, hd⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hd, h⟩
      · exact Or.inr ⟨hd, h⟩
    · rintro (⟨hd, h⟩ | ⟨hd, h⟩) <;> exact ⟨by omega, hd⟩
  have hcard_eq : A.card = B.card := by
    refine Finset.card_bij (fun d _ => m / d) ?_ ?_ ?_
    · intro d hd
      simp only [A, B, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      rcases hd with ⟨⟨hdvd, hm0⟩, hdlt⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm
      refine ⟨⟨Nat.div_dvd_of_dvd hdvd, hm0⟩, ?_⟩
      have hmul : d * (m / d) = r * r := by rw [Nat.mul_div_cancel' hdvd, hr]
      nlinarith
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [A, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      have h1 : m / (m / d₁) = d₁ := Nat.div_div_self hd₁.1.1 hd₁.1.2
      have h2 : m / (m / d₂) = d₂ := Nat.div_div_self hd₂.1.1 hd₂.1.2
      rw [← h1, heq, h2]
    · intro b hb
      simp only [A, B, Finset.mem_filter, Nat.mem_divisors] at hb ⊢
      rcases hb with ⟨⟨hdvd, hm0⟩, hblt⟩
      have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hdvd hm
      have hmul : b * (m / b) = r * r := by rw [Nat.mul_div_cancel' hdvd, hr]
      refine ⟨m / b, ⟨⟨Nat.div_dvd_of_dvd hdvd, hm0⟩, by nlinarith⟩, ?_⟩
      exact Nat.div_div_self hdvd hm0
  have hcard_tot : m.divisors.card = 1 + A.card + B.card := by
    have h1 := Finset.card_erase_add_one hr_mem
    rw [hunion, Finset.card_union_of_disjoint hdisj] at h1
    omega
  omega
