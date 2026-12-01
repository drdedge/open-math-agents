import OMAReductions.R_oeis_a072808_R1

private lemma split_two_pow : ∀ m : ℕ, 0 < m → ∃ a u : ℕ, m = 2 ^ a * u ∧ u % 2 = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases h2 : m % 2 = 0
    · have hm' : 0 < m / 2 := by omega
      have hlt : m / 2 < m := by omega
      obtain ⟨a, u, hmul, hodd⟩ := ih (m / 2) hlt hm'
      refine ⟨a + 1, u, ?_, hodd⟩
      rw [pow_succ, mul_comm (2 ^ a) 2, mul_assoc, ← hmul]
      omega
    · exact ⟨0, m, by simp, by omega⟩

private lemma sum_mod_two_eq_card_odd (S : Finset ℕ) :
    (∑ d ∈ S, d) % 2 = (S.filter (fun d => d % 2 = 1)).card % 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    by_cases hodd : a % 2 = 1
    · rw [if_pos hodd, Finset.card_insert_of_notMem (by simp [ha])]
      omega
    · rw [if_neg hodd]
      omega

private lemma isSquare_of_odd_card_divisors {u : ℕ} (hu : 0 < u) (hodd : u.divisors.card % 2 = 1) :
    ∃ t : ℕ, u = t ^ 2 := by
  let Slt := u.divisors.filter (fun d => d * d < u)
  let Seq := u.divisors.filter (fun d => d * d = u)
  let Sgt := u.divisors.filter (fun d => u < d * d)
  have hcard_eq : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun d _ => u / d) ?_ ?_ ?_
    · intro d hd
      simp only [Slt, Sgt, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      rcases hd with ⟨⟨hdvd, hne⟩, hlt⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hu
      have hmul : d * (u / d) = u := Nat.mul_div_cancel' hdvd
      refine ⟨⟨Nat.div_dvd_of_dvd hdvd, hne⟩, ?_⟩
      have hdg : d < u / d := by nlinarith
      nlinarith
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [Slt, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      have h1 := Nat.mul_div_cancel' hd₁.1.1
      have h2 := Nat.mul_div_cancel' hd₂.1.1
      have hqpos : 0 < u / d₁ := by
        have : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁.1.1 hu
        nlinarith
      rw [heq] at h1 hqpos
      exact Nat.eq_of_mul_eq_mul_right hqpos (h1.trans h2.symm)
    · intro b hb
      simp only [Slt, Sgt, Finset.mem_filter, Nat.mem_divisors] at hb ⊢
      rcases hb with ⟨⟨hdvd, hne⟩, hgt⟩
      have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hdvd hu
      have hmul : b * (u / b) = u := Nat.mul_div_cancel' hdvd
      have hlt : u / b < b := by nlinarith
      refine ⟨u / b, ⟨⟨Nat.div_dvd_of_dvd hdvd, hne⟩, by nlinarith⟩, ?_⟩
      exact Nat.div_div_self hdvd hne
  have hpart : u.divisors.card = Slt.card + Seq.card + Sgt.card := by
    have h1 : u.divisors = (Slt ∪ Seq) ∪ Sgt := by
      ext d
      simp only [Slt, Seq, Sgt, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hd
        rcases lt_trichotomy (d * d) u with h | h | h
        · exact Or.inl (Or.inl ⟨hd, h⟩)
        · exact Or.inl (Or.inr ⟨hd, h⟩)
        · exact Or.inr ⟨hd, h⟩
      · rintro ((⟨hd, _⟩ | ⟨hd, _⟩) | ⟨hd, _⟩) <;> exact hd
    have hd1 : Disjoint Slt Seq := by
      rw [Finset.disjoint_left]
      intro d h1 h2
      simp only [Slt, Seq, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (Slt ∪ Seq) Sgt := by
      rw [Finset.disjoint_left]
      intro d h1 h2
      simp only [Slt, Seq, Sgt, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    rw [h1, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hpos : 0 < Seq.card := by omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
  simp only [Seq, Finset.mem_filter] at ht
  exact ⟨t, by rw [sq, ht.2]⟩

theorem OMA.solution : OMA.R_oeis_a072808_R1.H1 := by
  intro m hm hodd
  have hge3 : 3 ≤ m := by
    by_contra hlt
    push_neg at hlt
    have hphi : Nat.totient m = 1 := by
      interval_cases m <;> decide
    rw [hphi, Nat.mod_one] at hodd
    exact Nat.not_odd_zero hodd
  have hphi_even : Even (Nat.totient m) := Nat.totient_even (by omega)
  have hsigma_odd : Odd (ArithmeticFunction.sigma 1 m) := by
    rcases hphi_even with ⟨k, hk⟩
    rcases hodd with ⟨r, hr⟩
    have hdiv := Nat.div_add_mod (ArithmeticFunction.sigma 1 m) (Nat.totient m)
    set q := ArithmeticFunction.sigma 1 m / Nat.totient m
    refine ⟨k * q + r, ?_⟩
    calc ArithmeticFunction.sigma 1 m
        = Nat.totient m * q + ArithmeticFunction.sigma 1 m % Nat.totient m := hdiv.symm
      _ = (k + k) * q + (2 * r + 1) := by rw [hr, hk]
      _ = 2 * (k * q + r) + 1 := by ring
  rw [ArithmeticFunction.sigma_one_apply] at hsigma_odd
  have hsum_mod : (∑ d ∈ m.divisors, d) % 2 = 1 := by
    rcases hsigma_odd with ⟨r, hr⟩; omega
  rw [sum_mod_two_eq_card_odd] at hsum_mod
  obtain ⟨a, u, hmul, hu_odd⟩ := split_two_pow m hm
  have hu_pos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with rfl | h
    · simp at hu_odd
    · exact h
  have hfilt_eq : m.divisors.filter (fun d => d % 2 = 1) = u.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hd_odd⟩
      refine ⟨?_, hu_pos.ne'⟩
      rw [hmul] at hdvd
      have hcop : Nat.Coprime d (2 ^ a) := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hd_odd)).pow_right a
      exact hcop.dvd_of_dvd_mul_left hdvd
    · rintro ⟨hdvd, _⟩
      refine ⟨⟨hmul ▸ dvd_mul_of_dvd_right hdvd (2 ^ a), hm.ne'⟩, ?_⟩
      rcases hdvd with ⟨c, rfl⟩
      rw [Nat.mul_mod] at hu_odd
      have hd2 : d % 2 = 0 ∨ d % 2 = 1 := by omega
      rcases hd2 with h0 | h1
      · simp [h0] at hu_odd
      · exact h1
  rw [hfilt_eq] at hsum_mod
  obtain ⟨t, ht⟩ := isSquare_of_odd_card_divisors hu_pos hsum_mod
  rcases Nat.even_or_odd a with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · refine ⟨2 ^ b * t, Or.inl ?_⟩
    rw [hmul, ht]
    ring
  · refine ⟨2 ^ b * t, Or.inr ?_⟩
    rw [hmul, ht]
    ring
