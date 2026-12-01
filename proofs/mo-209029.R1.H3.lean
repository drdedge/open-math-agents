import OMAReductions.R_mo_209029_R1

theorem OMA.solution : OMA.R_mo_209029_R1.H3 := by
  intro a d ha0 hd0 hrec
  classical
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := by
    intro k
    cases k with
    | zero => omega
    | succ k =>
      have hk := (hrec k).1.1.1
      have hstep := (hrec k).2
      omega
  have ha_inj : Function.Injective a := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have hk := (hrec k).1.1
      have hstep := (hrec k).2
      exact absurd (by linarith [hij, hstep]) (hk.2.2 i (by omega))
    · rfl
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      have hk := (hrec k).1.1
      have hstep := (hrec k).2
      exact absurd (by linarith [hij, hstep]) (hk.2.2 j (by omega))
  have hd_inj : Function.Injective d := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have hk := (hrec k).1.1
      exact absurd hij (hk.2.1 i (by omega))
    · rfl
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      have hk := (hrec k).1.1
      have hstep := (hrec k).2
      exact absurd hij.symm (hk.2.1 j (by omega))
  intro z hz
  by_contra hmiss_z
  have hex_miss : ∃ n : ℕ, 0 < n ∧ ∀ k : ℕ, a k ≠ (n : ℤ) := by
    refine ⟨z.toNat, by omega, fun k hk => hmiss_z ⟨k, ?_⟩⟩
    omega
  let n : ℕ := Nat.find hex_miss
  have hn_spec := Nat.find_spec hex_miss
  have hn_pos : 0 < n := hn_spec.1
  have hn_miss : ∀ k : ℕ, a k ≠ (n : ℤ) := hn_spec.2
  have hbelow : ∀ m : ℕ, 0 < m → m < n → ∃ k : ℕ, a k = (m : ℤ) := by
    intro m hm1 hmn
    by_contra hnone
    push Not at hnone
    exact Nat.find_min hex_miss hmn ⟨hm1, hnone⟩
  have hK_ex : ∃ K : ℕ, ∀ m : ℕ, 0 < m → m < n → ∃ k ≤ K, a k = (m : ℤ) := by
    let S : Finset ℕ := (Finset.Ico 1 n).image fun m =>
      if h : 0 < m ∧ m < n then Classical.choose (hbelow m h.1 h.2) else 0
    refine ⟨S.sup id, fun m hm1 hmn => ?_⟩
    have hm_mem : m ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hm1, hmn⟩
    refine ⟨Classical.choose (hbelow m hm1 hmn), ?_, Classical.choose_spec (hbelow m hm1 hmn)⟩
    have hmemS : Classical.choose (hbelow m hm1 hmn) ∈ S := by
      rw [Finset.mem_image]
      refine ⟨m, hm_mem, ?_⟩
      simp [hm1, hmn]
    exact Finset.le_sup (f := id) hmemS
  obtain ⟨K, hK⟩ := hK_ex
  have ha_gt_n : ∀ k : ℕ, K < k → (n : ℤ) < a k := by
    intro k hk
    have hk_pos : 0 < a k := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hj := (hrec j).1.1.1
      have hstep := (hrec j).2
      omega
    by_contra hle
    have hlt : a k < (n : ℤ) := lt_of_le_of_ne (not_lt.mp hle) (hn_miss k)
    obtain ⟨i, hiK, hai⟩ := hK (a k).toNat (by omega) (by omega)
    have hEq : a i = a k := by omega
    have := ha_inj hEq
    omega
  -- For every j ≥ K + 1, n - a j is a negative difference already in {d 0, ..., d j}
  have hused : ∀ j : ℕ, K + 1 ≤ j → ∃ i ≤ j, d i = (n : ℤ) - a j := by
    intro j hj
    have hgt1 : (n : ℤ) < a (j + 1) := ha_gt_n (j + 1) (by omega)
    have hstep := (hrec j).2
    have hd_gt : (n : ℤ) - a j < d (j + 1) := by linarith
    by_contra hnot
    push Not at hnot
    have hadm : (n : ℤ) - a j ∈ {h : ℤ | -a j < h ∧ (∀ i ≤ j, d i ≠ h) ∧ ∀ i ≤ j, a i ≠ a j + h} := by
      refine ⟨by omega, fun i hi => hnot i hi, fun i _ => ?_⟩
      simpa using hn_miss i
    have hle := (hrec j).1.2 hadm
    omega
  -- Therefore for any k ≥ K + 1, at least k - K indices i ≤ k have d i < 0
  have hneg_card : ∀ k : ℕ, K + 1 ≤ k →
      k - K ≤ ((Finset.range (k + 1)).filter fun i => d i < 0).card := by
    intro k hk
    let A : Finset ℕ := Finset.Icc (K + 1) k
    have hA_card : A.card = k - K := by simp [A, Nat.card_Icc]
    let f : ℕ → ℤ := fun j => (n : ℤ) - a j
    have hf_inj : Set.InjOn f A := fun j₁ _ j₂ _ h => ha_inj (by dsimp [f] at h; linarith)
    have hsub : A.image f ⊆ ((Finset.range (k + 1)).filter fun i => d i < 0).image d := by
      intro y hy
      rw [Finset.mem_image] at hy ⊢
      obtain ⟨j, hjA, rfl⟩ := hy
      have hj1 : K + 1 ≤ j := (Finset.mem_Icc.mp hjA).1
      have hjk : j ≤ k := (Finset.mem_Icc.mp hjA).2
      obtain ⟨i, hij, hdi⟩ := hused j hj1
      have hgt : (n : ℤ) < a j := ha_gt_n j (by omega)
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by linarith⟩, hdi⟩
    calc
      k - K = A.card := hA_card.symm
      _ = (A.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ (((Finset.range (k + 1)).filter fun i => d i < 0).image d).card := Finset.card_le_card hsub
      _ ≤ ((Finset.range (k + 1)).filter fun i => d i < 0).card := Finset.card_image_le
  -- Consequently, at most K + 1 indices in ALL of ℕ have 0 ≤ d i
  have hnonneg_card : ∀ k : ℕ, K + 1 ≤ k →
      ((Finset.range (k + 1)).filter fun i => 0 ≤ d i).card ≤ K + 1 := by
    intro k hk
    have hpart := Finset.card_filter_add_card_filter_not
      (s := Finset.range (k + 1)) (p := fun i => d i < 0)
    have hneg := hneg_card k hk
    have hcomp : ((Finset.range (k + 1)).filter fun i => ¬ d i < 0) =
        ((Finset.range (k + 1)).filter fun i => 0 ≤ d i) := by
      ext i; simp [not_lt]
    rw [hcomp, Finset.card_range] at hpart
    omega
  -- Hence there is M such that d k < 0 for all k > M
  have hfin_nonneg : {i : ℕ | 0 ≤ d i}.Finite := by
    by_contra hinf
    have hinf' : {i : ℕ | 0 ≤ d i}.Infinite := hinf
    obtain ⟨S, hSsub, hScard⟩ := hinf'.exists_subset_card_eq (K + 2)
    let M : ℕ := max (K + 1) (S.sup id)
    have hS_sub_range : S ⊆ (Finset.range (M + 1)).filter fun i => 0 ≤ d i := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by have h1 : i ≤ S.sup id := Finset.le_sup (f := id) hi; omega, hSsub hi⟩
    have hle1 : S.card ≤ ((Finset.range (M + 1)).filter fun i => 0 ≤ d i).card :=
      Finset.card_le_card hS_sub_range
    have hle2 := hnonneg_card M (le_max_left _ _)
    omega
  let Spos : Finset ℕ := hfin_nonneg.toFinset
  let M : ℕ := Spos.sup id + 1
  have hd_neg_after : ∀ k : ℕ, M ≤ k → d k < 0 := by
    intro k hk
    by_contra hge
    push Not at hge
    have hk_mem : k ∈ Spos := hfin_nonneg.mem_toFinset.mpr hge
    have hle : k ≤ Spos.sup id := Finset.le_sup (f := id) hk_mem
    omega
  have hdec : ∀ t : ℕ, a (M + t) ≤ a M - (t : ℤ) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep := (hrec (M + t)).2
      have hneg := hd_neg_after (M + t + 1) (by omega)
      have hadd : M + (t + 1) = M + t + 1 := by omega
      rw [hadd, hstep]
      push_cast
      linarith
  have hbad := hdec ((a M).toNat + 1)
  have hnon := ha_nonneg (M + ((a M).toNat + 1))
  omega
