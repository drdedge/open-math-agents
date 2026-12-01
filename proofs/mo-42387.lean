import OMAStatements.S_mo_42387

open OMA.S_mo_42387

private def isPow2 (n : ℕ) : Prop := ∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ k

private noncomputable def aFun (w : List (Fin 2)) : ℕ :=
  open Classical in
  if w.length < 2 then 0
  else if isPow2 w.length then
    if w = List.replicate w.length 0 then 2 else 0
  else
    if w = List.replicate w.length 0 ∨
       w = 1 :: List.replicate (w.length - 1) 0 ∨
       w = 0 :: 1 :: List.replicate (w.length - 2) 0 then 1 else 0

private lemma card_words (n : ℕ) :
    (Finset.univ.image (fun f : Fin n → Fin 2 => List.ofFn f)).card = 2 ^ n := by
  rw [Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

private lemma mem_top_lang (w : List (Fin 2)) : w ∈ (⊤ : Language (Fin 2)) :=
  Set.mem_univ w

private lemma set_words_eq (n : ℕ) :
    {w : List (Fin 2) | w ∈ (⊤ : Language (Fin 2)) ∧ w.length = n} =
      ((Finset.univ.image (fun f : Fin n → Fin 2 => List.ofFn f)) : Set (List (Fin 2))) := by
  ext w
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨_, hlen⟩
    subst hlen
    exact ⟨fun i => w.get i, List.ofFn_get w⟩
  · rintro ⟨f, rfl⟩
    exact ⟨mem_top_lang _, List.length_ofFn⟩

private lemma finsum_words {β : Type*} [AddCommMonoid β] (n : ℕ) (g : List (Fin 2) → β) :
    (∑ᶠ w ∈ {w : List (Fin 2) | w ∈ (⊤ : Language (Fin 2)) ∧ w.length = n}, g w) =
      ∑ w ∈ (Finset.univ.image (fun f : Fin n → Fin 2 => List.ofFn f)), g w := by
  rw [set_words_eq n, finsum_mem_coe_finset]

private lemma sum_pow2_aFun (n : ℕ) :
    (∑ᶠ w ∈ {w : List (Fin 2) | w ∈ (⊤ : Language (Fin 2)) ∧ w.length = n}, (2 : ℚ) ^ aFun w) =
      if n < 2 then (2 : ℚ) ^ n else (2 : ℚ) ^ n + 3 := by
  classical
  rw [finsum_words]
  set S : Finset (List (Fin 2)) := Finset.univ.image (fun f : Fin n → Fin 2 => List.ofFn f)
  have hmem : ∀ w : List (Fin 2), w ∈ S ↔ w.length = n := by
    intro w
    have := set_words_eq n
    have hw : w ∈ (S : Set (List (Fin 2))) ↔ w ∈ {w : List (Fin 2) | w ∈ (⊤ : Language (Fin 2)) ∧ w.length = n} := by
      rw [this]
    simpa [mem_top_lang] using hw
  by_cases hn2 : n < 2
  · rw [if_pos hn2]
    have h1 : ∀ w ∈ S, (2 : ℚ) ^ aFun w = 1 := by
      intro w hw
      have hl : w.length = n := (hmem w).mp hw
      simp [aFun, hl, hn2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, card_words n, nsmul_eq_mul, mul_one, Nat.cast_pow,
      Nat.cast_ofNat]
  · rw [if_neg hn2]
    have hge2 : 2 ≤ n := by omega
    by_cases hp : isPow2 n
    · let w₀ : List (Fin 2) := List.replicate n 0
      have hw₀ : w₀ ∈ S := (hmem w₀).mpr (List.length_replicate)
      have h1 : ∀ w ∈ S, (2 : ℚ) ^ aFun w = 1 + if w = w₀ then (3 : ℚ) else 0 := by
        intro w hw
        have hl : w.length = n := (hmem w).mp hw
        unfold aFun
        rw [hl, if_neg hn2, if_pos hp]
        by_cases heq : w = w₀
        · subst heq; simp [w₀]; norm_num
        · simp [w₀, heq]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, card_words n,
        nsmul_eq_mul, mul_one, Finset.sum_ite_eq', if_pos hw₀, Nat.cast_pow, Nat.cast_ofNat]
    · let w₀ : List (Fin 2) := List.replicate n 0
      let w₁ : List (Fin 2) := 1 :: List.replicate (n - 1) 0
      let w₂ : List (Fin 2) := 0 :: 1 :: List.replicate (n - 2) 0
      have hw₀ : w₀ ∈ S := (hmem w₀).mpr (by simp [w₀])
      have hw₁ : w₁ ∈ S := (hmem w₁).mpr (by simp [w₁]; omega)
      have hw₂ : w₂ ∈ S := (hmem w₂).mpr (by simp [w₂]; omega)
      have hne01 : w₀ ≠ w₁ := by
        intro h
        have h0 : w₀[0]? = w₁[0]? := congrArg (fun l => l[0]?) h
        have hr : w₀ = 0 :: List.replicate (n - 1) 0 := by
          cases n with
          | zero => omega
          | succ m => rfl
        rw [hr] at h0
        simp [w₁] at h0
      have hne02 : w₀ ≠ w₂ := by
        intro h
        have h1 : w₀[1]? = w₂[1]? := congrArg (fun l => l[1]?) h
        have hr : w₀ = 0 :: 0 :: List.replicate (n - 2) 0 := by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
          rfl
        rw [hr] at h1
        simp [w₂] at h1
      have hne12 : w₁ ≠ w₂ := by
        intro h
        have h0 : w₁[0]? = w₂[0]? := congrArg (fun l => l[0]?) h
        simp [w₁, w₂] at h0
      have h1 : ∀ w ∈ S, (2 : ℚ) ^ aFun w =
          1 + (if w = w₀ then (1 : ℚ) else 0) + (if w = w₁ then 1 else 0) + (if w = w₂ then 1 else 0) := by
        intro w hw
        have hl : w.length = n := (hmem w).mp hw
        unfold aFun
        rw [hl, if_neg hn2, if_neg hp]
        by_cases e0 : w = w₀
        · subst e0; simp [w₀, hne01, hne02]; norm_num
        · by_cases e1 : w = w₁
          · subst e1; simp [w₀, w₁, hne01.symm, hne12]; norm_num
          · by_cases e2 : w = w₂
            · subst e2; simp [w₀, w₁, w₂, hne02.symm, hne12.symm]; norm_num
            · simp [w₀, w₁, w₂, e0, e1, e2]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_const, card_words n, nsmul_eq_mul, mul_one,
        Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq',
        if_pos hw₀, if_pos hw₁, if_pos hw₂, Nat.cast_pow, Nat.cast_ofNat]
      ring

open Classical in
private lemma sum_aFun (n : ℕ) :
    (∑ᶠ w ∈ {w : List (Fin 2) | w ∈ (⊤ : Language (Fin 2)) ∧ w.length = n}, (aFun w : ℚ)) =
      if n < 2 then 0 else if isPow2 n then 2 else 3 := by
  classical
  rw [finsum_words]
  set S : Finset (List (Fin 2)) := Finset.univ.image (fun f : Fin n → Fin 2 => List.ofFn f)
  have hmem : ∀ w : List (Fin 2), w ∈ S ↔ w.length = n := by
    intro w
    have := set_words_eq n
    have hw : w ∈ (S : Set (List (Fin 2))) ↔ w ∈ {w : List (Fin 2) | w ∈ (⊤ : Language (Fin 2)) ∧ w.length = n} := by
      rw [this]
    simpa [mem_top_lang] using hw
  by_cases hn2 : n < 2
  · rw [if_pos hn2]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hl : w.length = n := (hmem w).mp hw
    simp [aFun, hl, hn2]
  · rw [if_neg hn2]
    have hge2 : 2 ≤ n := by omega
    by_cases hp : isPow2 n
    · rw [if_pos hp]
      let w₀ : List (Fin 2) := List.replicate n 0
      have hw₀ : w₀ ∈ S := (hmem w₀).mpr List.length_replicate
      have h1 : ∀ w ∈ S, (aFun w : ℚ) = if w = w₀ then 2 else 0 := by
        intro w hw
        have hl : w.length = n := (hmem w).mp hw
        unfold aFun
        rw [hl, if_neg hn2, if_pos hp]
        by_cases heq : w = w₀ <;> simp [w₀, heq]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq', if_pos hw₀]
    · rw [if_neg hp]
      let w₀ : List (Fin 2) := List.replicate n 0
      let w₁ : List (Fin 2) := 1 :: List.replicate (n - 1) 0
      let w₂ : List (Fin 2) := 0 :: 1 :: List.replicate (n - 2) 0
      have hw₀ : w₀ ∈ S := (hmem w₀).mpr (by simp [w₀])
      have hw₁ : w₁ ∈ S := (hmem w₁).mpr (by simp [w₁]; omega)
      have hw₂ : w₂ ∈ S := (hmem w₂).mpr (by simp [w₂]; omega)
      have hne01 : w₀ ≠ w₁ := by
        intro h
        have h0 : w₀[0]? = w₁[0]? := congrArg (fun l => l[0]?) h
        have hr : w₀ = 0 :: List.replicate (n - 1) 0 := by cases n with | zero => omega | succ m => rfl
        rw [hr] at h0; simp [w₁] at h0
      have hne02 : w₀ ≠ w₂ := by
        intro h
        have h1 : w₀[1]? = w₂[1]? := congrArg (fun l => l[1]?) h
        have hr : w₀ = 0 :: 0 :: List.replicate (n - 2) 0 := by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩; rfl
        rw [hr] at h1; simp [w₂] at h1
      have hne12 : w₁ ≠ w₂ := by
        intro h
        have h0 : w₁[0]? = w₂[0]? := congrArg (fun l => l[0]?) h
        simp [w₁, w₂] at h0
      have h1 : ∀ w ∈ S, (aFun w : ℚ) =
          (if w = w₀ then (1 : ℚ) else 0) + (if w = w₁ then 1 else 0) + (if w = w₂ then 1 else 0) := by
        intro w hw
        have hl : w.length = n := (hmem w).mp hw
        unfold aFun
        rw [hl, if_neg hn2, if_neg hp]
        by_cases e0 : w = w₀
        · subst e0; simp [w₀, hne01, hne02]
        · by_cases e1 : w = w₁
          · subst e1; simp [w₀, w₁, hne01.symm, hne12]
          · by_cases e2 : w = w₂
            · subst e2; simp [w₀, w₁, w₂, hne02.symm, hne12.symm]
            · simp [w₀, w₁, w₂, e0, e1, e2]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq',
        if_pos hw₀, if_pos hw₁, if_pos hw₂]
      norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_42387.main) := by
  intro hmain
  have hreg : (⊤ : Language (Fin 2)).IsRegular := by
    refine ⟨Unit, inferInstance, ⟨fun _ _ => (), (), {()}⟩, ?_⟩
    ext w
    simp [DFA.mem_accepts, mem_top_lang]
  have hrat1 : IsRationalSeries (PowerSeries.mk fun n =>
      ∑ᶠ w ∈ {w : List (Fin 2) | w ∈ (⊤ : Language (Fin 2)) ∧ w.length = n}, (2 : ℚ) ^ aFun w) := by
    -- Q = (1 - 2X)(1 - X) = 1 - 3X + 2X^2; Q * F is a polynomial of degree ≤ 3!
    let Q : Polynomial ℚ := 1 - 3 * Polynomial.X + 2 * Polynomial.X ^ 2
    let P : Polynomial ℚ := 1 - Polynomial.X + 3 * Polynomial.X ^ 2 - 6 * Polynomial.X ^ 3
    refine ⟨P, Q, ?_, ?_⟩
    · simp [Q]
    · ext n
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hQcoeff : ∀ i : ℕ, (Q : PowerSeries ℚ).coeff i =
          if i = 0 then 1 else if i = 1 then -3 else if i = 2 then 2 else 0 := by
        intro i
        rw [Polynomial.coeff_coe]
        dsimp only [Q]
        rcases i with _ | _ | _ | i <;> simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow] <;> norm_num
      have hPcoeff : (P : PowerSeries ℚ).coeff n =
          if n = 0 then 1 else if n = 1 then -1 else if n = 2 then 3 else if n = 3 then -6 else 0 := by
        rw [Polynomial.coeff_coe]
        dsimp only [P]
        rcases n with _ | _ | _ | _ | n <;> simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow] <;> norm_num
      simp_rw [hQcoeff, PowerSeries.coeff_mk, sum_pow2_aFun]
      rw [hPcoeff]
      rcases n with _ | _ | _ | _ | m
      · simp
      · simp [Finset.sum_range_succ]; norm_num
      · simp [Finset.sum_range_succ]; norm_num
      · simp [Finset.sum_range_succ]; norm_num
      · have hsplit : ∀ k, (∑ x ∈ Finset.range (k + 5),
            (if x = 0 then (1 : ℚ) else if x = 1 then -3 else if x = 2 then 2 else 0) *
              (if k + 4 - x < 2 then (2 : ℚ) ^ (k + 4 - x) else (2 : ℚ) ^ (k + 4 - x) + 3)) =
            1 * ((2 : ℚ) ^ (k + 4) + 3) + (-3) * ((2 : ℚ) ^ (k + 3) + 3) +
              2 * ((2 : ℚ) ^ (k + 2) + 3) := by
          intro k
          have hsub : ∀ i ∈ Finset.range (k + 5), i ∉ ({0, 1, 2} : Finset ℕ) →
              (if i = 0 then (1 : ℚ) else if i = 1 then -3 else if i = 2 then 2 else 0) *
                (if k + 4 - i < 2 then (2 : ℚ) ^ (k + 4 - i) else (2 : ℚ) ^ (k + 4 - i) + 3) = 0 := by
            intro i _ hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [hi.1, hi.2.1, hi.2.2]
          rw [← Finset.sum_subset (show ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (k + 5) by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rw [Finset.mem_range]; omega) hsub]
          simp [Finset.sum_insert]
          ring
        have hstep := hsplit m
        have hzero : (1 : ℚ) * ((2 : ℚ) ^ (m + 4) + 3) + (-3) * ((2 : ℚ) ^ (m + 3) + 3) +
            2 * ((2 : ℚ) ^ (m + 2) + 3) = 0 := by
          have h1 : (2 : ℚ) ^ (m + 4) = 4 * (2 : ℚ) ^ (m + 2) := by
            rw [show m + 4 = (m + 2) + 2 by omega]; ring
          have h2 : (2 : ℚ) ^ (m + 3) = 2 * (2 : ℚ) ^ (m + 2) := by
            rw [show m + 3 = (m + 2) + 1 by omega]; ring
          rw [h1, h2]; ring
        have hzero_rhs : (if m + 1 + 1 + 1 + 1 = 0 then (1 : ℚ)
            else if m + 1 + 1 + 1 + 1 = 1 then -1
            else if m + 1 + 1 + 1 + 1 = 2 then 3
            else if m + 1 + 1 + 1 + 1 = 3 then -6 else 0) = 0 := by
          simp
        rw [hzero_rhs, show (m + 1 + 1 + 1 + 1).succ = m + 5 by omega,
            show m + 1 + 1 + 1 + 1 = m + 4 by omega, hstep, hzero]
  have hrat2 := hmain 2 Nat.prime_two (Fin 2) ⊤ hreg aFun hrat1
  rcases hrat2 with ⟨P, Q, hQ0, hPQ⟩
  classical
  set d := max Q.natDegree P.natDegree + 2
  -- Choose k ≥ 3 such that 2 ^ (k - 1) > d (so 2 ^ k - d > 2 ^ (k - 1) > 2)
  set k := d + 3
  have hk_pow : d + 2 < 2 ^ (k - 1) := by
    have hlt : k - 1 < 2 ^ (k - 1) := Nat.lt_two_pow_self
    omega
  have hnotpow : ∀ m : ℕ, 2 ^ (k - 1) < m → m < 2 ^ k → ¬ isPow2 m := by
    rintro m hlo hhi ⟨j, hj2, rfl⟩
    have hj_gt : k - 1 < j := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlo
    have hj_lt : j < k := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hhi
    omega
  have hcoeff_eq : ∀ N, P.natDegree < N → Q.natDegree ≤ N →
      (∑ i ∈ Finset.range (Q.natDegree + 1),
        Q.coeff i * (if N - i < 2 then (0 : ℚ) else if isPow2 (N - i) then 2 else 3)) = 0 := by
    intro N hN hleN
    have h1 := congrArg (PowerSeries.coeff N) hPQ
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hN] at h1
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
    simp_rw [Polynomial.coeff_coe, PowerSeries.coeff_mk, sum_aFun] at h1
    refine Eq.trans (Finset.sum_subset (Finset.range_mono (by omega : Q.natDegree + 1 ≤ N + 1)) ?_) h1
    intro i hi hni
    rw [Finset.mem_range] at hi hni
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have h2k_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  have heq1 := hcoeff_eq (2 ^ k - 1) (by omega) (by omega)
  have heq2 := hcoeff_eq (2 ^ k) (by omega) (by omega)
  have hsum1 : (∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * (3 : ℚ)) = 0 := by
    rw [← heq1]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hge2 : ¬ (2 ^ k - 1 - i < 2) := by omega
    have hnp : ¬ isPow2 (2 ^ k - 1 - i) := hnotpow _ (by omega) (by omega)
    rw [if_neg hge2, if_neg hnp]
  have hsum2 : Q.coeff 0 * 2 +
      (∑ i ∈ Finset.Ico 1 (Q.natDegree + 1), Q.coeff i * (3 : ℚ)) = 0 := by
    rw [← heq2]
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _)]
    congr 1
    · have hge2 : ¬ (2 ^ k - 0 < 2) := by omega
      have hp : isPow2 (2 ^ k - 0) := ⟨k, by omega, by omega⟩
      rw [if_neg hge2, if_pos hp]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      have hge2 : ¬ (2 ^ k - i < 2) := by omega
      have hnp : ¬ isPow2 (2 ^ k - i) := hnotpow _ (by omega) (by omega)
      rw [if_neg hge2, if_neg hnp]
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _)] at hsum1
  apply hQ0
  linarith
