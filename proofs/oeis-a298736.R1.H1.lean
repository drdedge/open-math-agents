import OMAReductions.R_oeis_a298736_R1

open OMA.S_oeis_a298736

private lemma pr_prime (n : ℕ) : (pr n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (n - 1)

private lemma s_set_nonempty (n : ℕ) :
    {x : ℕ | Even x ∧ pr n < x ∧
      ∀ p : ℕ, p.Prime → p ≤ pr n → (1 < x - p ∧ ¬ (x - p).Prime)}.Nonempty := by
  let M := Nat.factorial (pr n + 2)
  have hp2 : 2 ≤ pr n := (pr_prime n).two_le
  have hM_ge : 4 * pr n ≤ M := by
    have h2 : Nat.factorial (pr n + 2) = (pr n + 2) * (pr n + 1) * Nat.factorial (pr n) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; ring
    have h3 : pr n ≤ Nat.factorial (pr n) := Nat.self_le_factorial (pr n)
    have h4 : 4 ≤ (pr n + 2) * (pr n + 1) := by nlinarith
    have h5 : (pr n + 2) * (pr n + 1) * pr n ≤ M := by
      rw [show M = Nat.factorial (pr n + 2) from rfl, h2]
      exact Nat.mul_le_mul_left _ h3
    have h6 : 4 * pr n ≤ (pr n + 2) * (pr n + 1) * pr n := Nat.mul_le_mul_right _ h4
    omega
  refine ⟨M, ?_, ?_, ?_⟩
  · exact even_iff_two_dvd.mpr (Nat.dvd_factorial (by decide) (by omega))
  · omega
  · intro p hp hple
    have hpdvd : p ∣ M := Nat.dvd_factorial hp.pos (by omega)
    have h2p : 2 * p < M := by omega
    refine ⟨by have := hp.two_le; omega, ?_⟩
    intro hprime
    have hpdvd' : p ∣ M - p := Nat.dvd_sub_self_right.mpr (Or.inl hpdvd)
    rcases (Nat.dvd_prime hprime).mp hpdvd' with h1 | h2
    · exact hp.ne_one h1
    · omega

private lemma prime_le_pr_of_lt_pr_succ {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hlt : p < pr (n + 1)) : p ≤ pr n := by
  unfold pr at hlt ⊢
  have hidx : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  have hlt_idx : Nat.count Nat.Prime p < n := by
    by_contra hge
    push Not at hge
    have hle : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime p) :=
      (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone hge
    rw [hidx] at hle
    simpa [Nat.add_sub_cancel] using not_lt_of_ge hle hlt
  have hle_idx : Nat.count Nat.Prime p ≤ n - 1 := by omega
  have hle := (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone hle_idx
  rwa [hidx] at hle

theorem OMA.solution : OMA.R_oeis_a298736_R1.H1 := by
  constructor
  · intro hG n hn
    unfold a
    have hmem := Nat.sInf_mem (s_set_nonempty n)
    change Even (s n) ∧ pr n < s n ∧
      ∀ p : ℕ, p.Prime → p ≤ pr n → (1 < s n - p ∧ ¬ (s n - p).Prime) at hmem
    by_contra hneg
    have hlt : s n < pr (n + 1) := by omega
    rcases hmem.1 with ⟨m, hm⟩
    have hm2 : 2 ≤ m := by
      have := (pr_prime n).two_le
      omega
    obtain ⟨p, q, hp, hq, hpq⟩ := hG m hm2
    have hsn_eq : s n = p + q := by omega
    have hplt : p < pr (n + 1) := by
      have := hq.pos
      omega
    have hple : p ≤ pr n := prime_le_pr_of_lt_pr_succ hn hp hplt
    have hnotp := (hmem.2.2 p hp hple).2
    have hsub : s n - p = q := by omega
    rw [hsub] at hnotp
    exact hnotp hq
  · intro hA m hm h1 h2 h3
    by_contra hno
    push Not at hno
    let k := Nat.count Nat.Prime (2 * m)
    have hk1 : 1 ≤ k := by
      have : 0 < Nat.count Nat.Prime (2 * m) := by
        rw [Nat.count_eq_card_filter_range]
        exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩⟩
      omega
    have hpr_lt : pr k < 2 * m := by
      unfold pr
      have h1' : k - 1 < Nat.count Nat.Prime (2 * m) := by omega
      exact (Nat.nth_lt_of_lt_count h1')
    have hpr_ge : 2 * m ≤ pr (k + 1) := by
      unfold pr
      simp only [Nat.add_sub_cancel]
      by_contra hlt
      push Not at hlt
      have hcnt : Nat.count Nat.Prime (Nat.nth Nat.Prime k) = k :=
        Nat.count_nth_of_infinite Nat.infinite_setOf_prime k
      have hle : Nat.count Nat.Prime (Nat.nth Nat.Prime k) < Nat.count Nat.Prime (2 * m) :=
        Nat.count_strict_mono (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime k) hlt
      omega
    have hpr_ge4 : 2 * m + 4 ≤ pr (k + 1) := by
      have hp := pr_prime (k + 1)
      have hne0 : pr (k + 1) ≠ 2 * m := by
        intro heq; rw [heq] at hp
        have := (Nat.dvd_prime hp).mp (dvd_mul_right 2 m)
        omega
      have hne1 : pr (k + 1) ≠ 2 * m + 1 := fun heq => h2 (heq ▸ hp)
      have hne2 : pr (k + 1) ≠ 2 * m + 2 := by
        intro heq; rw [heq] at hp
        have h2d : 2 ∣ 2 * m + 2 := ⟨m + 1, by ring⟩
        have := (Nat.dvd_prime hp).mp h2d
        omega
      have hne3 : pr (k + 1) ≠ 2 * m + 3 := fun heq => h3 (heq ▸ hp)
      omega
    have hmem : 2 * m ∈ {x : ℕ | Even x ∧ pr k < x ∧
        ∀ p : ℕ, p.Prime → p ≤ pr k → (1 < x - p ∧ ¬ (x - p).Prime)} := by
      refine ⟨⟨m, by ring⟩, hpr_lt, fun p hp hple => ?_⟩
      have hp_ne : p ≠ 2 * m - 1 := fun heq => h1 (heq ▸ hp)
      refine ⟨by omega, fun hq => hno p (2 * m - p) hp hq (by omega)⟩
    have hs_le : s k ≤ 2 * m := Nat.sInf_le hmem
    have ha_nonneg := hA k hk1
    unfold a at ha_nonneg
    omega
