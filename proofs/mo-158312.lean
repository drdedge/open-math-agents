import OMAStatements.S_mo_158312

open MvPolynomial

private lemma mem_span_xy_pow_iff {k : Type*} [CommRing k] (n : ℕ)
    (p : MvPolynomial (Fin 2) k) :
    p ∈ (Ideal.span {(X (0 : Fin 2) * X (1 : Fin 2) : MvPolynomial (Fin 2) k)}) ^ n ↔
      ∀ d : Fin 2 →₀ ℕ, d 0 < n ∨ d 1 < n → p.coeff d = 0 := by
  let xy : MvPolynomial (Fin 2) k := X 0 * X 1
  let e : Fin 2 →₀ ℕ := Finsupp.single 0 n + Finsupp.single 1 n
  have hxy_pow : xy ^ n = monomial e (1 : k) := by
    have h0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ n = monomial (Finsupp.single 0 n) 1 := by
      rw [X_pow_eq_monomial]
    have h1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) k) ^ n = monomial (Finsupp.single 1 n) 1 := by
      rw [X_pow_eq_monomial]
    simp only [xy, mul_pow, h0, h1, monomial_mul, mul_one, e]
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨q, rfl⟩ d hd
    rw [hxy_pow, coeff_monomial_mul']
    split_ifs with hle
    · have h0 : n ≤ d 0 := by
        have := hle 0
        simp [e] at this
        exact this
      have h1 : n ≤ d 1 := by
        have := hle 1
        simp [e] at this
        exact this
      omega
    · rfl
  · intro hzero
    classical
    let q : MvPolynomial (Fin 2) k :=
      ∑ d ∈ p.support, monomial (d - e) (p.coeff d)
    refine ⟨q, ?_⟩
    rw [hxy_pow, Finset.mul_sum]
    conv_lhs => rw [p.as_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [mem_support_iff] at hd
    have hnot : ¬ (d 0 < n ∨ d 1 < n) := fun h => hd (hzero d h)
    have hle : e ≤ d := by
      intro i
      fin_cases i
      · change e 0 ≤ d 0
        have he0 : e 0 = n := by simp [e]
        omega
      · change e 1 ≤ d 1
        have he1 : e 1 = n := by simp [e]
        omega
    rw [monomial_mul, one_mul, add_tsub_cancel_of_le hle]

private lemma adic_eval_compat {R : Type*} [CommRing R] (I : Ideal R)
    (x : AdicCompletion I R) {m n : ℕ} (hmn : m ≤ n) (p : R)
    (hp : Ideal.Quotient.mk (I ^ n) p = AdicCompletion.evalₐ I n x) :
    Ideal.Quotient.mk (I ^ m) p = AdicCompletion.evalₐ I m x := by
  have htr : AdicCompletion.transitionMap I R hmn (x.val n) = x.val m := x.property hmn
  have hx_eq : x.val n = Submodule.Quotient.mk p := by
    have h1 := AdicCompletion.factor_evalₐ_eq_eval I (n := n) x (by simp)
    rw [← hp, AdicCompletion.eval_apply] at h1
    exact h1.symm
  have hxm : x.val m = Submodule.Quotient.mk p := by
    rw [← htr, hx_eq]
    rfl
  have h2 := AdicCompletion.factor_eval_eq_evalₐ I (n := m) x (by simp)
  rw [AdicCompletion.eval_apply, hxm] at h2
  simpa using h2

private noncomputable def repOf {k : Type*} [CommRing k]
    (x : AdicCompletion
      (Ideal.span {(X (0 : Fin 2) * X (1 : Fin 2) : MvPolynomial (Fin 2) k)})
      (MvPolynomial (Fin 2) k))
    (n : ℕ) : MvPolynomial (Fin 2) k :=
  Quotient.out (AdicCompletion.evalₐ _ n x)

private lemma mk_repOf {k : Type*} [CommRing k]
    (x : AdicCompletion
      (Ideal.span {(X (0 : Fin 2) * X (1 : Fin 2) : MvPolynomial (Fin 2) k)})
      (MvPolynomial (Fin 2) k))
    (n : ℕ) :
    Ideal.Quotient.mk _ (repOf x n) = AdicCompletion.evalₐ _ n x :=
  Quotient.out_eq _

private lemma coeff_repOf_eq {k : Type*} [CommRing k]
    (x : AdicCompletion
      (Ideal.span {(X (0 : Fin 2) * X (1 : Fin 2) : MvPolynomial (Fin 2) k)})
      (MvPolynomial (Fin 2) k))
    (d : Fin 2 →₀ ℕ) (n : ℕ) (hn : d 0 < n ∨ d 1 < n) (p : MvPolynomial (Fin 2) k)
    (hp : Ideal.Quotient.mk _ p = AdicCompletion.evalₐ _ n x) :
    p.coeff d = (repOf x (min (d 0) (d 1) + 1)).coeff d := by
  let I : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {(X 0 * X 1 : MvPolynomial (Fin 2) k)}
  let m := min (d 0) (d 1) + 1
  have hmn : m ≤ n := by omega
  have hp_m : Ideal.Quotient.mk (I ^ m) p = AdicCompletion.evalₐ I m x :=
    adic_eval_compat I x hmn p hp
  have hq_m : Ideal.Quotient.mk (I ^ m) (repOf x m) = AdicCompletion.evalₐ I m x := mk_repOf x m
  have hsub : p - repOf x m ∈ I ^ m := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hp_m, hq_m, sub_self]
  have h0 := (mem_span_xy_pow_iff m (p - repOf x m)).mp hsub d (by
    rcases le_total (d 0) (d 1) with h | h
    · left; omega
    · right; omega)
  rw [coeff_sub] at h0
  exact sub_eq_zero.mp h0

private noncomputable def toPSFun {k : Type*} [CommRing k]
    (x : AdicCompletion
      (Ideal.span {(X (0 : Fin 2) * X (1 : Fin 2) : MvPolynomial (Fin 2) k)})
      (MvPolynomial (Fin 2) k)) : MvPowerSeries (Fin 2) k :=
  fun d => (repOf x (min (d 0) (d 1) + 1)).coeff d

private lemma coeff_toPSFun {k : Type*} [CommRing k]
    (x : AdicCompletion
      (Ideal.span {(X (0 : Fin 2) * X (1 : Fin 2) : MvPolynomial (Fin 2) k)})
      (MvPolynomial (Fin 2) k)) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (toPSFun x) = (repOf x (min (d 0) (d 1) + 1)).coeff d := rfl

private noncomputable def toPowerSeries {k : Type*} [CommRing k] :
    AdicCompletion
      (Ideal.span {(X (0 : Fin 2) * X (1 : Fin 2) : MvPolynomial (Fin 2) k)})
      (MvPolynomial (Fin 2) k) →+* MvPowerSeries (Fin 2) k where
  toFun := toPSFun
  map_one' := by
    ext d
    rw [coeff_toPSFun]
    have h1 := coeff_repOf_eq (k := k) 1 d (min (d 0) (d 1) + 1)
      (by rcases le_total (d 0) (d 1) with h | h <;> [left; right] <;> omega)
      1 (by simp)
    rw [← h1, coeff_one, MvPowerSeries.coeff_one]
    by_cases hd : d = 0 <;> simp [hd, eq_comm]
  map_mul' x y := by
    ext d
    rw [coeff_toPSFun, MvPowerSeries.coeff_mul]
    let n := d 0 + d 1 + 1
    have hpx : Ideal.Quotient.mk _ (repOf x n) = AdicCompletion.evalₐ _ n x := mk_repOf x n
    have hpy : Ideal.Quotient.mk _ (repOf y n) = AdicCompletion.evalₐ _ n y := mk_repOf y n
    have hpxy : Ideal.Quotient.mk _ (repOf x n * repOf y n) = AdicCompletion.evalₐ _ n (x * y) := by
      rw [map_mul, hpx, hpy, map_mul]
    have hmul := coeff_repOf_eq (x * y) d n (by left; omega) (repOf x n * repOf y n) hpxy
    rw [← hmul, coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨a, b⟩ hab
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have ha0 : a 0 < n := by
      have : a 0 + b 0 = d 0 := by rw [← Finsupp.add_apply, hab]
      omega
    have hb0 : b 0 < n := by
      have : a 0 + b 0 = d 0 := by rw [← Finsupp.add_apply, hab]
      omega
    rw [coeff_toPSFun, coeff_toPSFun,
      coeff_repOf_eq x a n (Or.inl ha0) (repOf x n) hpx,
      coeff_repOf_eq y b n (Or.inl hb0) (repOf y n) hpy]
  map_zero' := by
    ext d
    rw [coeff_toPSFun, MvPowerSeries.coeff_zero]
    have h0 := coeff_repOf_eq (k := k) 0 d (min (d 0) (d 1) + 1)
      (by rcases le_total (d 0) (d 1) with h | h <;> [left; right] <;> omega)
      0 (by simp)
    rw [← h0, coeff_zero]
  map_add' x y := by
    ext d
    rw [coeff_toPSFun, map_add, coeff_toPSFun, coeff_toPSFun]
    let n := min (d 0) (d 1) + 1
    have hpx : Ideal.Quotient.mk _ (repOf x n) = AdicCompletion.evalₐ _ n x := mk_repOf x n
    have hpy : Ideal.Quotient.mk _ (repOf y n) = AdicCompletion.evalₐ _ n y := mk_repOf y n
    have hpxy : Ideal.Quotient.mk _ (repOf x n + repOf y n) = AdicCompletion.evalₐ _ n (x + y) := by
      rw [map_add, hpx, hpy, map_add]
    have hadd := coeff_repOf_eq (x + y) d n
      (by rcases le_total (d 0) (d 1) with h | h <;> [left; right] <;> omega)
      (repOf x n + repOf y n) hpxy
    rw [← hadd, coeff_add]

private lemma exists_lex_min_nonzero {k : Type*} [CommRing k]
    (f : MvPowerSeries (Fin 2) k) (hf : f ≠ 0) :
    ∃ a b : ℕ, MvPowerSeries.coeff (Finsupp.single 0 a + Finsupp.single 1 b) f ≠ 0 ∧
      ∀ d : Fin 2 →₀ ℕ, MvPowerSeries.coeff d f ≠ 0 →
        a < d 0 ∨ (a = d 0 ∧ b ≤ d 1) := by
  classical
  have hex : ∃ d : Fin 2 →₀ ℕ, MvPowerSeries.coeff d f ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hf
    ext d
    exact hall d
  have hex0 : ∃ n : ℕ, ∃ d : Fin 2 →₀ ℕ, d 0 = n ∧ MvPowerSeries.coeff d f ≠ 0 := by
    obtain ⟨d, hd⟩ := hex
    exact ⟨d 0, d, rfl, hd⟩
  let a := Nat.find hex0
  have ha_spec := Nat.find_spec hex0
  have hex1 : ∃ m : ℕ, ∃ d : Fin 2 →₀ ℕ, d 0 = a ∧ d 1 = m ∧ MvPowerSeries.coeff d f ≠ 0 := by
    obtain ⟨d, hd0, hdf⟩ := ha_spec
    exact ⟨d 1, d, hd0, rfl, hdf⟩
  let b := Nat.find hex1
  obtain ⟨d₀, hd₀0, hd₀1, hd₀f⟩ := Nat.find_spec hex1
  have hd₀_eq : d₀ = Finsupp.single 0 a + Finsupp.single 1 b := by
    ext i
    fin_cases i
    · simp [hd₀0]
    · simp [hd₀1, b]
  rw [hd₀_eq] at hd₀f
  refine ⟨a, b, hd₀f, fun d hd => ?_⟩
  have hge_a : a ≤ d 0 := Nat.find_min' hex0 ⟨d, rfl, hd⟩
  by_cases hlt : a < d 0
  · exact Or.inl hlt
  · right
    have heq : a = d 0 := by omega
    refine ⟨heq, Nat.find_min' hex1 ⟨d, heq.symm, rfl, hd⟩⟩

private lemma mvPowerSeries_fin2_isDomain {k : Type*} [CommRing k] [IsDomain k] :
    IsDomain (MvPowerSeries (Fin 2) k) := by
  haveI : Nontrivial (MvPowerSeries (Fin 2) k) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have h0 := congrArg (MvPowerSeries.coeff 0) h
    simp at h0
  haveI : NoZeroDivisors (MvPowerSeries (Fin 2) k) := by
    constructor
    intro f g hfg
    by_contra hne
    push_neg at hne
    obtain ⟨a₁, b₁, hf1, hmin1⟩ := exists_lex_min_nonzero f hne.1
    obtain ⟨a₂, b₂, hg1, hmin2⟩ := exists_lex_min_nonzero g hne.2
    let d₁ : Fin 2 →₀ ℕ := Finsupp.single 0 a₁ + Finsupp.single 1 b₁
    let d₂ : Fin 2 →₀ ℕ := Finsupp.single 0 a₂ + Finsupp.single 1 b₂
    have hc := congrArg (MvPowerSeries.coeff (d₁ + d₂)) hfg
    rw [MvPowerSeries.coeff_mul, map_zero] at hc
    have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (d₁ + d₂),
        MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g =
        MvPowerSeries.coeff d₁ f * MvPowerSeries.coeff d₂ g := by
      rw [Finset.sum_eq_single (d₁, d₂)]
      · intro p hp hne_p
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        by_cases hfp : MvPowerSeries.coeff p.1 f = 0
        · simp [hfp]
        · by_cases hgp : MvPowerSeries.coeff p.2 g = 0
          · simp [hgp]
          · exfalso
            have h1 := hmin1 p.1 hfp
            have h2 := hmin2 p.2 hgp
            have hsum0 : p.1 0 + p.2 0 = a₁ + a₂ := by
              have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) hp
              simp [d₁, d₂] at this
              exact this
            have hsum1 : p.1 1 + p.2 1 = b₁ + b₂ := by
              have := congrArg (fun u : Fin 2 →₀ ℕ => u 1) hp
              simp [d₁, d₂] at this
              exact this
            have hp1_eq : p.1 = d₁ := by
              ext i; fin_cases i <;> simp [d₁] <;> omega
            have hp2_eq : p.2 = d₂ := by
              ext i; fin_cases i <;> simp [d₂] <;> omega
            exact hne_p (Prod.ext hp1_eq hp2_eq)
      · intro hnot
        have hmem : (d₁, d₂) ∈ Finset.HasAntidiagonal.antidiagonal (d₁ + d₂) :=
          (Finset.HasAntidiagonal.mem_antidiagonal (n := d₁ + d₂) (a := (d₁, d₂))).mpr rfl
        exact absurd hmem hnot
    rw [hsum] at hc
    exact mul_ne_zero hf1 hg1 hc
  exact NoZeroDivisors.to_isDomain _

theorem OMA.solution : type_of% @OMA.S_mo_158312.main := by
  intro k _ _
  haveI : IsDomain (MvPowerSeries (Fin 2) k) := mvPowerSeries_fin2_isDomain
  have hinj : Function.Injective (toPowerSeries (k := k)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [map_zero, ← mk_repOf x n, Ideal.Quotient.eq_zero_iff_mem, mem_span_xy_pow_iff]
    intro d hd
    have hcd := coeff_repOf_eq x d n hd (repOf x n) (mk_repOf x n)
    have hx0 : MvPowerSeries.coeff d (toPowerSeries x) = 0 := by rw [hx, map_zero]
    change (repOf x (min (d 0) (d 1) + 1)).coeff d = 0 at hx0
    rw [hcd, hx0]
  exact Function.Injective.isDomain toPowerSeries hinj
