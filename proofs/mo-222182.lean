import OMAStatements.S_mo_222182

open Filter
open scoped Topology
open OMA.S_mo_222182

private def reduceCore (M : ℕ) : ℕ → ℕ
  | n =>
      if h : n ≤ 1 ∨ n / n.minFac ≤ M then n
      else
        have hlt : n / n.minFac < n := by
          have hn2 : 2 ≤ n := by omega
          exact Nat.div_lt_self (by omega) (Nat.Prime.one_lt (Nat.minFac_prime (by omega)))
        reduceCore M (n / n.minFac)
termination_by n => n

private lemma reduceCore_of_le {M n : ℕ} (h : n / n.minFac ≤ M) : reduceCore M n = n := by
  rw [reduceCore]; simp [h]

private lemma reduceCore_dvd (M n : ℕ) : reduceCore M n ∣ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      rw [reduceCore]
      split_ifs with h
      · exact dvd_rfl
      · have hn2 : 2 ≤ n := by omega
        have hlt : n / n.minFac < n :=
          Nat.div_lt_self (by omega) (Nat.Prime.one_lt (Nat.minFac_prime (by omega)))
        have hdvd1 := ih (n / n.minFac) hlt
        exact dvd_trans hdvd1 (Nat.div_dvd_of_dvd (Nat.minFac_dvd n))

private lemma reduceCore_mem_candidate {M N n : ℕ} (hM : 0 < M) (hn : n ∈ Finset.Icc 1 N) :
    reduceCore M n ∈ candidate M N := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      rw [reduceCore]
      split_ifs with h
      · rcases h with hn1 | hle
        · have hn_eq : n = 1 := by
            have := (Finset.mem_Icc.mp hn).1; omega
          subst hn_eq
          refine Finset.mem_filter.mpr ⟨hn, ?_⟩
          simp; omega
        · exact Finset.mem_filter.mpr ⟨hn, hle⟩
      · have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
        have hn2 : 2 ≤ n := by omega
        have hlt : n / n.minFac < n :=
          Nat.div_lt_self (by omega) (Nat.Prime.one_lt (Nat.minFac_prime (by omega)))
        have hpos : 1 ≤ n / n.minFac := by
          have := Nat.div_pos (Nat.minFac_le (by omega)) (Nat.minFac_pos n)
          omega
        exact ih (n / n.minFac) hlt (Finset.mem_Icc.mpr ⟨hpos, by omega⟩)

private lemma reduceCore_gt_of_not_le {M n : ℕ} (hM : 0 < M) (h : M < n / n.minFac) :
    M < reduceCore M n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      rw [reduceCore]
      have hn2 : 2 ≤ n := by
        by_contra hlt2
        have hn1 : n ≤ 1 := by omega
        interval_cases n <;> simp at h <;> omega
      have hnot : ¬ (n ≤ 1 ∨ n / n.minFac ≤ M) := by omega
      rw [dif_neg hnot]
      have hlt : n / n.minFac < n :=
        Nat.div_lt_self (by omega) (Nat.Prime.one_lt (Nat.minFac_prime (by omega)))
      by_cases hnext : (n / n.minFac) / (n / n.minFac).minFac ≤ M
      · rw [reduceCore_of_le hnext]; exact h
      · exact ih (n / n.minFac) hlt (by omega)

private lemma gcd_le_of_lt {M N a b : ℕ}
    (ha : 1 ≤ a ∧ a ≤ N ∧ a / a.minFac ≤ M)
    (hb : 1 ≤ b ∧ b ≤ N ∧ b / b.minFac ≤ M)
    (hlt : a < b) : a.gcd b ≤ M := by
  have hg_dvd_b : a.gcd b ∣ b := Nat.gcd_dvd_right a b
  have hg_le_a : a.gcd b ≤ a := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left a b)
  have hg_lt_b : a.gcd b < b := by omega
  have hb2 : 2 ≤ b := by omega
  obtain ⟨k, hk⟩ := hg_dvd_b
  have hk2 : 2 ≤ k := by
    by_contra hk1
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> omega
  have hmf : b.minFac ≤ k := by
    have hk_dvd : k ∣ b := ⟨a.gcd b, by linarith⟩
    have hmf_le_k : k.minFac ≤ k := Nat.minFac_le (by omega)
    have hbmf_le : b.minFac ≤ k.minFac :=
      Nat.minFac_le_of_dvd (Nat.Prime.two_le (Nat.minFac_prime (by omega)))
        (dvd_trans (Nat.minFac_dvd k) hk_dvd)
    omega
  have hmul : a.gcd b * b.minFac ≤ b := by
    calc a.gcd b * b.minFac ≤ a.gcd b * k := Nat.mul_le_mul_left _ hmf
      _ = b := hk.symm
  have hle_div : a.gcd b ≤ b / b.minFac :=
    (Nat.le_div_iff_mul_le (Nat.minFac_pos b)).mpr hmul
  exact le_trans hle_div hb.2.2

private lemma candidate_admissible (M N : ℕ) : Admissible M N (candidate M N) := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro a ha b hb hab
  simp only [Finset.mem_coe, candidate, Finset.mem_filter, Finset.mem_Icc] at ha hb
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact gcd_le_of_lt ⟨ha.1.1, ha.1.2, ha.2⟩ ⟨hb.1.1, hb.1.2, hb.2⟩ hlt
  · rw [Nat.gcd_comm]
    exact gcd_le_of_lt ⟨hb.1.1, hb.1.2, hb.2⟩ ⟨ha.1.1, ha.1.2, ha.2⟩ hlt

private lemma exists_smooth_prod_small (ε : ℝ) (hε : 0 < ε) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧
      ∏ p ∈ S, (1 - (1 : ℝ) / p) < ε := by
  have hnot : ¬ Summable (fun p : Nat.Primes => (1 : ℝ) / (p.1 : ℝ)) := by
    intro hsum
    exact Nat.Primes.not_summable_one_div (by simpa [one_div] using hsum)
  have hge_exp : ∀ S : Finset Nat.Primes,
      ∏ p ∈ S, (1 - (1 : ℝ) / (p.1 : ℝ)) ≤ Real.exp (- ∑ p ∈ S, (1 : ℝ) / (p.1 : ℝ)) := by
    intro S
    have hnn : ∀ p ∈ S, 0 ≤ 1 - (1 : ℝ) / (p.1 : ℝ) := by
      intro p _
      have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2.two_le
      have : (1 : ℝ) / (p.1 : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    calc ∏ p ∈ S, (1 - (1 : ℝ) / (p.1 : ℝ))
        ≤ ∏ p ∈ S, Real.exp (-(1 : ℝ) / (p.1 : ℝ)) := by
          apply Finset.prod_le_prod hnn
          intro p _
          have h1 := Real.add_one_le_exp (-(1 : ℝ) / (p.1 : ℝ))
          have h2 : 1 - (1 : ℝ) / (p.1 : ℝ) = -(1 : ℝ) / (p.1 : ℝ) + 1 := by ring
          linarith
      _ = Real.exp (∑ p ∈ S, -(1 : ℝ) / (p.1 : ℝ)) := (Real.exp_sum _ _).symm
      _ = Real.exp (- ∑ p ∈ S, (1 : ℝ) / (p.1 : ℝ)) := by
          rw [← Finset.sum_neg_distrib]
          congr 1; apply Finset.sum_congr rfl; intro p _; ring
  have hunb : ∃ S : Finset Nat.Primes, Real.log (1 / ε) + 1 < ∑ p ∈ S, (1 : ℝ) / (p.1 : ℝ) := by
    by_contra hall
    push_neg at hall
    apply hnot
    exact summable_of_sum_le (fun p => by positivity) hall
  obtain ⟨S, hS⟩ := hunb
  refine ⟨S.image (fun q : Nat.Primes => (q : ℕ)), fun p hp => ?_, ?_⟩
  · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact q.2
  · rw [Finset.prod_image (g := fun q : Nat.Primes => (q : ℕ)) (f := fun p : ℕ => 1 - (1 : ℝ) / p) (fun a _ b _ h => Subtype.ext h)]
    calc ∏ p ∈ S, (1 - (1 : ℝ) / (p.1 : ℝ))
        ≤ Real.exp (- ∑ p ∈ S, (1 : ℝ) / (p.1 : ℝ)) := hge_exp S
      _ < Real.exp (-(Real.log (1 / ε) + 1)) := Real.exp_lt_exp.mpr (by linarith)
      _ < Real.exp (- Real.log (1 / ε)) := Real.exp_lt_exp.mpr (by linarith)
      _ = ε := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

private lemma card_coprime_Icc_le (Q N : ℕ) (hQ : 0 < Q) :
    ((Finset.Icc 1 N).filter (fun n => Nat.Coprime n Q)).card ≤ (N / Q + 1) * Nat.totient Q := by
  let blocks := Finset.range (N / Q + 1)
  have hsub : (Finset.Icc 1 N).filter (fun n => Nat.Coprime n Q) ⊆
      blocks.biUnion (fun k => ((Finset.range Q).filter (fun r => Nat.Coprime Q r)).image (fun r => k * Q + r)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_biUnion]
    refine ⟨n / Q, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2)), ?_⟩
    rw [Finset.mem_image]
    refine ⟨n % Q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hQ), ?_⟩, ?_⟩
    · show Nat.gcd Q (n % Q) = 1
      rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hn.2
    · rw [mul_comm, Nat.div_add_mod]
  calc ((Finset.Icc 1 N).filter (fun n => Nat.Coprime n Q)).card
      ≤ (blocks.biUnion (fun k => ((Finset.range Q).filter (fun r => Nat.Coprime Q r)).image (fun r => k * Q + r))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ k ∈ blocks, (((Finset.range Q).filter (fun r => Nat.Coprime Q r)).image (fun r => k * Q + r)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ blocks, ((Finset.range Q).filter (fun r => Nat.Coprime Q r)).card := by
        apply Finset.sum_le_sum; intro k _; exact Finset.card_image_le
    _ = (N / Q + 1) * Nat.totient Q := by
        simp [blocks, Nat.totient_eq_card_coprime]

private lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((Nat.totient (∏ p ∈ S, p) : ℝ) / (∏ p ∈ S, p : ℕ)) = ∏ p ∈ S, (1 - (1 : ℝ) / p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
      have hp : p.Prime := hS p (Finset.mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        have hq_prime := hs q hq
        have hne : p ≠ q := fun h => hps (h ▸ hq)
        exact (Nat.coprime_primes hp hq_prime).mpr hne
      rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop,
        Nat.totient_prime hp]
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hs_pos : (0 : ℝ) < ((∏ q ∈ s, q : ℕ) : ℝ) := by
        exact_mod_cast Finset.prod_pos (fun q hq => (hs q hq).pos)
      rw [← ih hs]
      push_cast
      have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hp.one_le, Nat.cast_one]
      rw [hp1]
      field_simp [hp_pos.ne', hs_pos.ne']

theorem OMA.solution : type_of% @OMA.S_mo_222182.main := by
  constructor
  · intro M N hM
    refine ⟨⟨candidate M N, candidate_admissible M N, rfl⟩, ?_⟩
    rintro k ⟨A, hA, rfl⟩
    have hinj : Set.InjOn (reduceCore M) (A : Set ℕ) := by
      intro a ha b hb heq
      by_contra hne
      have hgt : M < reduceCore M a := by
        by_cases ha_le : a / a.minFac ≤ M
        · by_cases hb_le : b / b.minFac ≤ M
          · rw [reduceCore_of_le ha_le, reduceCore_of_le hb_le] at heq
            exact False.elim (hne heq)
          · rw [heq]
            exact reduceCore_gt_of_not_le hM (by omega)
        · exact reduceCore_gt_of_not_le hM (by omega)
      have hdvd_a : reduceCore M a ∣ a := reduceCore_dvd M a
      have hdvd_b : reduceCore M a ∣ b := heq ▸ reduceCore_dvd M b
      have hdvd_g : reduceCore M a ∣ a.gcd b := Nat.dvd_gcd hdvd_a hdvd_b
      have hg_pos : 0 < a.gcd b := by
        have ha_pos : 0 < a := (Finset.mem_Icc.mp (hA.1 ha)).1
        exact Nat.gcd_pos_of_pos_left b ha_pos
      have hle_g : reduceCore M a ≤ a.gcd b := Nat.le_of_dvd hg_pos hdvd_g
      have hM_ge : a.gcd b ≤ M := hA.2 ha hb hne
      omega
    have hmaps : Set.MapsTo (reduceCore M) (A : Set ℕ) (candidate M N : Set ℕ) :=
      fun a ha => reduceCore_mem_candidate hM (hA.1 ha)
    exact Finset.card_le_card_of_injOn (reduceCore M) hmaps hinj
  · intro M hM
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨S, hSprime, hSprod⟩ := exists_smooth_prod_small (ε / 2) (by linarith)
    let K := S.sup id
    let Q := ∏ p ∈ S, p
    have hQpos : 0 < Q := Finset.prod_pos (fun p hp => (hSprime p hp).pos)
    have hQr_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
    have htot_lt : (Nat.totient Q : ℝ) / (Q : ℝ) < ε / 2 := by
      rwa [totient_prod_primes S hSprime]
    have hM_ev : ∃ N₁ : ℕ, ∀ N ≥ N₁, ((K : ℝ) + 1) * ((M N : ℝ) / (N : ℝ)) < ε / 4 := by
      have hmul : Tendsto (fun N : ℕ => ((K : ℝ) + 1) * ((M N : ℝ) / (N : ℝ))) atTop (𝓝 0) := by
        simpa using hM.const_mul ((K : ℝ) + 1)
      rw [Metric.tendsto_atTop] at hmul
      obtain ⟨N₁, hN₁⟩ := hmul (ε / 4) (by linarith)
      refine ⟨N₁, fun N hN => ?_⟩
      have h := hN₁ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    obtain ⟨N₁, hN₁⟩ := hM_ev
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((4 * (Q : ℝ)) / ε)
    refine ⟨max 1 (max N₁ N₂), fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
    have hN_N1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hN_N2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    have hNr_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hsplit : candidate (M N) N ⊆
        Finset.Icc 1 (K * M N) ∪ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n Q) := by
      intro n hn
      simp only [candidate, Finset.mem_filter, Finset.mem_Icc] at hn
      by_cases hcop : Nat.Coprime n Q
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1, hcop⟩)
      · apply Finset.mem_union_left
        rw [Finset.mem_Icc]
        refine ⟨hn.1.1, ?_⟩
        have hnot_all : ¬ ∀ p ∈ S, Nat.Coprime n p := fun hall =>
          hcop (Nat.Coprime.prod_right hall)
        push_neg at hnot_all
        obtain ⟨p, hpS, hncop⟩ := hnot_all
        have hp := hSprime p hpS
        have hp_dvd : p ∣ n := by
          by_contra hndvd
          exact hncop ((hp.coprime_iff_not_dvd.mpr hndvd).symm)
        have hp_le_K : p ≤ K := Finset.le_sup (f := id) hpS
        have hmf_le : n.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hp_dvd
        have hmul : n = n.minFac * (n / n.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm
        calc n = n.minFac * (n / n.minFac) := hmul
          _ ≤ p * M N := Nat.mul_le_mul hmf_le hn.2
          _ ≤ K * M N := Nat.mul_le_mul_right _ hp_le_K
    have hcard_le : (candidate (M N) N).card ≤ K * M N + (N / Q + 1) * Nat.totient Q := by
      calc (candidate (M N) N).card
          ≤ (Finset.Icc 1 (K * M N) ∪ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n Q)).card :=
            Finset.card_le_card hsplit
        _ ≤ (Finset.Icc 1 (K * M N)).card +
              ((Finset.Icc 1 N).filter (fun n => Nat.Coprime n Q)).card := Finset.card_union_le _ _
        _ ≤ K * M N + (N / Q + 1) * Nat.totient Q := by
            have h1 : (Finset.Icc 1 (K * M N)).card = K * M N := by simp
            have h2 := card_coprime_Icc_le Q N hQpos
            omega
    have hcard_r : (extremal (M N) N : ℝ) ≤
        (K : ℝ) * (M N : ℝ) + ((N : ℝ) / (Q : ℝ) + 1) * (Nat.totient Q : ℝ) := by
      have hdiv : ((N / Q : ℕ) : ℝ) ≤ (N : ℝ) / (Q : ℝ) := Nat.cast_div_le
      have hcast : (extremal (M N) N : ℝ) ≤
          (K : ℝ) * (M N : ℝ) + (((N / Q : ℕ) : ℝ) + 1) * (Nat.totient Q : ℝ) := by
        exact_mod_cast hcard_le
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.totient Q)]
    have hdiv_r : (extremal (M N) N : ℝ) / (N : ℝ) ≤
        (K : ℝ) * ((M N : ℝ) / (N : ℝ)) + (Nat.totient Q : ℝ) / (Q : ℝ) + (Q : ℝ) / (N : ℝ) := by
      have htot_le_Q : (Nat.totient Q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.totient_le Q
      rw [div_le_iff₀ hNr_pos]
      have h1 : ((K : ℝ) * ((M N : ℝ) / (N : ℝ)) + (Nat.totient Q : ℝ) / (Q : ℝ) +
          (Q : ℝ) / (N : ℝ)) * (N : ℝ) =
          (K : ℝ) * (M N : ℝ) + ((N : ℝ) / (Q : ℝ)) * (Nat.totient Q : ℝ) + (Q : ℝ) := by
        field_simp [hNr_pos.ne', hQr_pos.ne']
      linarith
    have hterm1 : (K : ℝ) * ((M N : ℝ) / (N : ℝ)) < ε / 4 := by
      have := hN₁ N hN_N1
      nlinarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (M N)) hNr_pos.le]
    have hterm3 : (Q : ℝ) / (N : ℝ) < ε / 4 := by
      rw [div_lt_iff₀ hNr_pos]
      have hNgt : (4 * (Q : ℝ)) / ε < (N : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hN_N2)
      have := (div_lt_iff₀ hε).mp hNgt
      linarith
    linarith
