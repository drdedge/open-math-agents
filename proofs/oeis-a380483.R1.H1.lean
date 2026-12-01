import OMAReductions.R_oeis_a380483_R1

open OMA.S_oeis_a380483

private def strip23 : ℕ → ℕ → ℕ
  | 0, j => j
  | fuel + 1, j =>
    if j % 2 == 0 then strip23 fuel (j / 2)
    else if j % 3 == 0 then strip23 fuel (j / 3)
    else j

private lemma strip23_primeFactors : ∀ fuel j : ℕ, 0 < j → strip23 fuel j = 1 →
    ∀ q ∈ j.primeFactors, q = 2 ∨ q = 3 := by
  intro fuel
  induction fuel with
  | zero =>
    intro j _ hj q hq
    unfold strip23 at hj
    rw [hj] at hq
    simp at hq
  | succ fuel ih =>
    intro j hj hst q hq
    unfold strip23 at hst
    by_cases h2 : j % 2 = 0
    · simp only [beq_iff_eq, h2, ↓reduceIte] at hst
      have hj2 : j = 2 * (j / 2) := by omega
      have hpos2 : 0 < j / 2 := by omega
      rw [Nat.mem_primeFactors] at hq
      have hdvd : q ∣ 2 * (j / 2) := hj2 ▸ hq.2.1
      rcases hq.1.dvd_mul.mp hdvd with hq2 | hqd
      · left; exact (Nat.prime_dvd_prime_iff_eq hq.1 Nat.prime_two).mp hq2
      · exact ih (j / 2) hpos2 hst q (Nat.mem_primeFactors.mpr ⟨hq.1, hqd, by omega⟩)
    · by_cases h3 : j % 3 = 0
      · simp only [beq_iff_eq, h2, h3, ↓reduceIte] at hst
        have hj3 : j = 3 * (j / 3) := by omega
        have hpos3 : 0 < j / 3 := by omega
        rw [Nat.mem_primeFactors] at hq
        have hdvd : q ∣ 3 * (j / 3) := hj3 ▸ hq.2.1
        rcases hq.1.dvd_mul.mp hdvd with hq3 | hqd
        · right; exact (Nat.prime_dvd_prime_iff_eq hq.1 Nat.prime_three).mp hq3
        · exact ih (j / 3) hpos3 hst q (Nat.mem_primeFactors.mpr ⟨hq.1, hqd, by omega⟩)
      · simp only [beq_iff_eq, h2, h3, ↓reduceIte] at hst
        rw [hst] at hq
        simp at hq

private lemma strip23_eq_one_of_primeFactors : ∀ fuel j : ℕ, 0 < j → j < 2 ^ fuel →
    j.primeFactors ⊆ {2, 3} → strip23 fuel j = 1 := by
  intro fuel
  induction fuel with
  | zero => intro j hj hlt _; omega
  | succ fuel ih =>
    intro j hj hlt hpf
    unfold strip23
    by_cases h2 : j % 2 = 0
    · simp only [beq_iff_eq, h2, ↓reduceIte]
      have hsub : (j / 2).primeFactors ⊆ {2, 3} := fun q hq => by
        rw [Nat.mem_primeFactors] at hq
        exact hpf (Nat.mem_primeFactors.mpr ⟨hq.1, hq.2.1.trans ⟨2, by omega⟩, by omega⟩)
      exact ih (j / 2) (by omega) (by rw [pow_succ] at hlt; omega) hsub
    · by_cases h3 : j % 3 = 0
      · simp only [beq_iff_eq, h2, h3, ↓reduceIte]
        have hsub : (j / 3).primeFactors ⊆ {2, 3} := fun q hq => by
          rw [Nat.mem_primeFactors] at hq
          exact hpf (Nat.mem_primeFactors.mpr ⟨hq.1, hq.2.1.trans ⟨3, by omega⟩, by omega⟩)
        exact ih (j / 3) (by omega) (by rw [pow_succ] at hlt; omega) hsub
      · simp only [beq_iff_eq, h2, h3, ↓reduceIte]
        by_contra hne1
        have hge2 : 2 ≤ j := by omega
        obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : j ≠ 1)
        have hq_mem : q ∈ j.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd, by omega⟩
        have hq23 := hpf hq_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq23
        rcases hq23 with rfl | rfl
        · exact h2 (Nat.mod_eq_zero_of_dvd hq_dvd)
        · exact h3 (Nat.mod_eq_zero_of_dvd hq_dvd)

private def smooth26 : Finset ℕ :=
  {1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 27, 32, 36, 48, 54, 64, 72, 81, 96, 108, 128, 144, 162, 192, 216}

private def smooth24 : Finset ℕ :=
  {1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 27, 32, 36, 48, 54, 64, 72, 81, 96, 108, 128, 144, 162}

private lemma smooth26_card : smooth26.card = 26 := by decide
private lemma smooth24_card : smooth24.card = 24 := by decide

private lemma smooth26_ok : ∀ j ∈ smooth26, 1 ≤ j ∧ j ≤ 216 ∧ strip23 10 j = 1 := by decide +kernel
private lemma smooth24_ok : ∀ j ∈ Finset.Icc 1 186, strip23 10 j = 1 → j ∈ smooth24 := by decide +kernel

private lemma primeFactors_six_mul_prime {p : ℕ} (hp : p.Prime) :
    (6 * p).primeFactors = {2, 3, p} := by
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hdvd, _⟩
    rcases hq.dvd_mul.mp hdvd with h6 | hqp
    · have : q ≤ 6 := Nat.le_of_dvd (by omega) h6
      have h2 := hq.two_le
      interval_cases q
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hq (by decide)
      · exact absurd h6 (by decide)
      · exact absurd hq (by decide)
    · right; right; exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
  · rintro (rfl | rfl | rfl)
    · exact ⟨Nat.prime_two, ⟨3 * p, by ring⟩, by have := hp.pos; omega⟩
    · exact ⟨Nat.prime_three, ⟨2 * p, by ring⟩, by have := hp.pos; omega⟩
    · exact ⟨hp, ⟨6, by ring⟩, by have := hp.pos; omega⟩

private lemma A010846_ne_30_of_prime {p : ℕ} (hp : p.Prime) : A010846 (6 * p) ≠ 30 := by
  by_cases hp37 : 37 ≤ p
  · let M : Finset ℕ := {p, 2 * p, 3 * p, 4 * p, 6 * p}
    have hM_card : M.card = 5 := by
      have hp0 : 0 < p := hp.pos
      simp only [M]
      rw [Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_singleton]
    have hdisj : Disjoint smooth26 M := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have hok := smooth26_ok j hj1
      have hp_dvd : p ∣ j := by
        simp only [M, Finset.mem_insert, Finset.mem_singleton] at hj2
        rcases hj2 with hj2 | hj2 | hj2 | hj2 | hj2
        · rw [hj2]
        · rw [hj2]; exact ⟨2, by ring⟩
        · rw [hj2]; exact ⟨3, by ring⟩
        · rw [hj2]; exact ⟨4, by ring⟩
        · rw [hj2]; exact ⟨6, by ring⟩
      have hp_mem : p ∈ j.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, by omega⟩
      have := strip23_primeFactors 10 j (by omega) hok.2.2 p hp_mem
      omega
    have hsub : smooth26 ∪ M ⊆
        (Finset.Icc 1 (6 * p)).filter (fun j => j.primeFactors ⊆ (6 * p).primeFactors) := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc, primeFactors_six_mul_prime hp]
      rw [Finset.mem_union] at hj
      rcases hj with hj1 | hj2
      · have hok := smooth26_ok j hj1
        refine ⟨⟨hok.1, by omega⟩, fun q hq => ?_⟩
        rcases strip23_primeFactors 10 j (by omega) hok.2.2 q hq with rfl | rfl <;> simp
      · simp only [M, Finset.mem_insert, Finset.mem_singleton] at hj2
        have hpf : ∀ c : ℕ, (c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 6) →
            (c * p).primeFactors ⊆ {2, 3, p} := by
          intro c hc q hq
          rw [Nat.mem_primeFactors] at hq
          rcases hq.1.dvd_mul.mp hq.2.1 with hqc | hqp
          · have h2 := hq.1.two_le
            rcases hc with rfl | rfl | rfl | rfl | rfl
            · have := Nat.le_of_dvd (by omega) hqc; omega
            · have := Nat.le_of_dvd (by omega) hqc
              have hq2 : q = 2 := by omega
              rw [hq2]; simp
            · have := Nat.le_of_dvd (by omega) hqc
              interval_cases q
              · exact absurd hqc (by decide)
              · simp
            · have := Nat.le_of_dvd (by omega) hqc
              interval_cases q
              · simp
              · exact absurd hqc (by decide)
              · exact absurd hq.1 (by decide)
            · have := Nat.le_of_dvd (by omega) hqc
              interval_cases q
              · simp
              · simp
              · exact absurd hq.1 (by decide)
              · exact absurd hqc (by decide)
              · exact absurd hq.1 (by decide)
          · have hqp' := (Nat.prime_dvd_prime_iff_eq hq.1 hp).mp hqp
            simp [hqp']
        rcases hj2 with rfl | rfl | rfl | rfl | rfl
        · refine ⟨⟨by omega, by omega⟩, ?_⟩
          simpa using hpf 1 (Or.inl rfl)
        · exact ⟨⟨by omega, by omega⟩, hpf 2 (Or.inr (Or.inl rfl))⟩
        · exact ⟨⟨by omega, by omega⟩, hpf 3 (Or.inr (Or.inr (Or.inl rfl)))⟩
        · exact ⟨⟨by omega, by omega⟩, hpf 4 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
        · exact ⟨⟨by omega, by omega⟩, hpf 6 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, smooth26_card, hM_card] at hle
    unfold A010846
    omega
  · have hp31 : p ≤ 31 := by
      have hlt : p < 37 := by omega
      have h2 := hp.two_le
      by_contra hgt
      have hge32 : 32 ≤ p := by omega
      interval_cases p
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
    by_cases hp7 : p < 7
    · unfold A010846
      have hsub7 : (Finset.Icc 1 (6 * p)).filter
          (fun j => j.primeFactors ⊆ (6 * p).primeFactors) ⊆ (Finset.Icc 1 (6 * p)).erase 7 := by
        intro j hj
        rw [Finset.mem_filter] at hj
        refine Finset.mem_erase.mpr ⟨?_, hj.1⟩
        rintro rfl
        have h7mem : 7 ∈ (7 : ℕ).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨by decide, dvd_refl 7, by omega⟩
        have h7in := hj.2 h7mem
        rw [primeFactors_six_mul_prime hp] at h7in
        simp only [Finset.mem_insert, Finset.mem_singleton] at h7in
        omega
      have hle := Finset.card_le_card hsub7
      by_cases h7in : 7 ∈ Finset.Icc 1 (6 * p)
      · rw [Finset.card_erase_of_mem h7in, Nat.card_Icc] at hle
        have : p ≤ 5 := by
          have := hp.two_le
          interval_cases p
          · omega
          · omega
          · exact absurd hp (by decide)
          · omega
          · exact absurd hp (by decide)
        omega
      · rw [Finset.mem_Icc] at h7in
        have hle2 : ((Finset.Icc 1 (6 * p)).filter
            (fun j => j.primeFactors ⊆ (6 * p).primeFactors)).card ≤ (Finset.Icc 1 (6 * p)).card :=
          Finset.card_filter_le _ _
        rw [Nat.card_Icc] at hle2
        omega
    · let M : Finset ℕ := {p, 2 * p, 3 * p, 4 * p, 6 * p}
      have hsub : (Finset.Icc 1 (6 * p)).filter (fun j => j.primeFactors ⊆ (6 * p).primeFactors) ⊆
          smooth24 ∪ M := by
        intro j hj
        rw [Finset.mem_filter, Finset.mem_Icc, primeFactors_six_mul_prime hp] at hj
        rcases hj with ⟨⟨hj1, hjle⟩, hpf⟩
        rw [Finset.mem_union]
        by_cases hpd : p ∣ j
        · right
          obtain ⟨t, rfl⟩ := hpd
          have ht1 : 1 ≤ t := by nlinarith
          have ht6 : t ≤ 6 := by nlinarith
          have ht5 : t ≠ 5 := by
            rintro rfl
            have h5mem : 5 ∈ (p * 5).primeFactors :=
              Nat.mem_primeFactors.mpr ⟨by decide, ⟨p, by ring⟩, by omega⟩
            have := hpf h5mem
            simp at this
            omega
          simp only [M, Finset.mem_insert, Finset.mem_singleton]
          interval_cases t
          · left; ring
          · right; left; ring
          · right; right; left; ring
          · right; right; right; left; ring
          · exact absurd rfl ht5
          · right; right; right; right; ring
        · left
          have hpf23 : j.primeFactors ⊆ {2, 3} := fun q hq => by
            have hq3 := hpf hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq3 ⊢
            rcases hq3 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd (Nat.mem_primeFactors.mp hq).2.1 hpd
          have hst := strip23_eq_one_of_primeFactors 10 j (by omega) (by omega) hpf23
          exact smooth24_ok j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) hst
      have hle := Finset.card_le_card hsub
      have hun := Finset.card_union_le smooth24 M
      have h1 := Finset.card_insert_le p ({2 * p, 3 * p, 4 * p, 6 * p} : Finset ℕ)
      have h2 := Finset.card_insert_le (2 * p) ({3 * p, 4 * p, 6 * p} : Finset ℕ)
      have h3 := Finset.card_insert_le (3 * p) ({4 * p, 6 * p} : Finset ℕ)
      have h4 := Finset.card_insert_le (4 * p) ({6 * p} : Finset ℕ)
      simp only [Finset.card_singleton] at h4
      have hM_le : M.card ≤ 5 := by dsimp only [M]; omega
      have hS1 : smooth24.card = 24 := smooth24_card
      unfold A010846
      omega

theorem OMA.solution : OMA.R_oeis_a380483_R1.H1 := by
  unfold OMA.R_oeis_a380483_R1.H1 a
  have hno : ¬ ∃ k : ℕ, 1 ≤ k ∧ A010846 (6 * prime k) = 30 := by
    rintro ⟨k, _hk, heq⟩
    have hp : (prime k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k - 1)
    exact A010846_ne_30_of_prime hp heq
  rw [dif_neg hno]
