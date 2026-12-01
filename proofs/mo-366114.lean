import OMAStatements.S_mo_366114

open OMA.S_mo_366114

private lemma encode_injective {n : ℕ} {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) K) :
    Set.InjOn (encode b) {x : ℕ | x < 2 ^ (n + 1)} := by
  intro x hx y hy hxy
  have hbit : ∀ i : Fin (n + 1), x.testBit i.val = y.testBit i.val := by
    intro i
    have hrep := congrArg (fun v => b.repr v i) hxy
    simp only [encode, map_sum, map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hrep
    cases hxbit : x.testBit i.val <;> cases hybit : y.testBit i.val
    · rfl
    · rw [hxbit, hybit] at hrep
      exact absurd hrep (by decide)
    · rw [hxbit, hybit] at hrep
      exact absurd hrep (by decide)
    · rfl
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n + 1
  · exact hbit ⟨k, hk⟩
  · have hx0 : x.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hy0 : y.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [hx0, hy0]

private lemma encode_even_add_one {n : ℕ} {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) K) (k : ℕ) :
    encode b (2 * k + 1) = encode b (2 * k) + b 0 := by
  unfold encode
  have h0 : (2 * k + 1).testBit 0 = true := by simp [Nat.testBit_zero]
  have h0' : (2 * k).testBit 0 = false := by simp [Nat.testBit_zero]
  have hpos : ∀ i : Fin (n + 1), i ≠ 0 → (2 * k + 1).testBit i.val = (2 * k).testBit i.val := by
    intro i hi
    have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi_pos.ne'
    rw [hm, Nat.testBit_succ, Nat.testBit_succ]
    congr 1
    omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1)))]
  conv_rhs =>
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1)))]
  have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin (n + 1)),
      (if (2 * k + 1).testBit i.val then (1 : ZMod 2) else 0) • b i =
      ∑ i ∈ Finset.univ.erase (0 : Fin (n + 1)),
      (if (2 * k).testBit i.val then (1 : ZMod 2) else 0) • b i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hpos i (Finset.ne_of_mem_erase hi)]
  rw [hrest]
  simp only [Fin.val_zero, h0, h0', ↓reduceIte, Bool.false_eq_true, one_smul, zero_smul, zero_add]
  abel

private lemma encode_one {n : ℕ} {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) K) :
    encode b 1 = b 0 := by
  have h := encode_even_add_one b 0
  have hz : encode b 0 = 0 := by simp [encode]
  simpa [hz] using h

private lemma encode_two {n : ℕ} (hn : 1 ≤ n) {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) K) :
    encode b 2 = b ⟨1, by omega⟩ := by
  unfold encode
  rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (n + 1))]
  · have hbit1 : (2 : ℕ).testBit 1 = true := by decide
    simp [hbit1]
  · intro i _ hi
    have hiv : i.val ≠ 1 := fun h => hi (Fin.ext h)
    have hbit : (2 : ℕ).testBit i.val = false := by
      rcases hv : i.val with _ | m
      · decide
      · rcases m with _ | r
        · exact absurd hv hiv
        · simp [Nat.testBit_succ]
    simp [hbit]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem OMA.solution : type_of% @OMA.S_mo_366114.main := by
  intro n K _ _ b P hP
  by_cases hn : n = 0
  · subst hn; simp
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
  let f : Polynomial K := P.map (Polynomial.evalRingHom (encode b 1))
  have hf_deg : f.natDegree ≤ P.natDegree := Polynomial.natDegree_map_le
  have h1lt : 1 < 2 ^ (n + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hf_eval : ∀ x : ℕ, x < 2 ^ (n + 1) → f.eval (encode b x) = encode b (x + 1) :=
    fun x hx => hP x 1 hx h1lt
  let h : Polynomial K := f - Polynomial.X - Polynomial.C (b 0)
  have hchar2 : (2 : K) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) K) 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  have hne : h ≠ 0 := by
    intro h0
    have he1 := congrArg (Polynomial.eval (encode b 1)) h0
    simp only [h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_zero] at he1
    have h1lt : 1 < 2 ^ (n + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [hf_eval 1 h1lt, encode_one, encode_two hn1] at he1
    have hbb : b 0 + b 0 = 0 := by
      have : b 0 + b 0 = (2 : K) • b 0 := by rw [two_smul]
      rw [this, hchar2, zero_smul]
    have hb1_0 : b ⟨1, by omega⟩ = 0 := by
      calc b ⟨1, by omega⟩ = (b ⟨1, by omega⟩ - b 0 - b 0) + (b 0 + b 0) := by abel
        _ = 0 + 0 := by rw [he1, hbb]
        _ = 0 := add_zero 0
    exact b.ne_zero ⟨1, by omega⟩ hb1_0
  classical
  let S : Finset K := (Finset.range (2 ^ n)).image (fun k => encode b (2 * k))
  have hScard : S.card = 2 ^ n := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range (2 ^ n)
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      have h2k := encode_injective b (by show 2 * k₁ < 2 ^ (n + 1); rw [pow_succ']; omega)
        (by show 2 * k₂ < 2 ^ (n + 1); rw [pow_succ']; omega) heq
      omega
  have hSroots : ∀ r ∈ S, r ∈ h.roots := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
    rw [Finset.mem_range] at hk
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    simp only [h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hlt : 2 * k < 2 ^ (n + 1) := by rw [pow_succ']; omega
    rw [hf_eval (2 * k) hlt, encode_even_add_one]
    abel
  have hle_roots : S.card ≤ h.roots.card := by
    have hsub : S.val ⊆ h.roots := fun r hr => hSroots r hr
    exact Multiset.card_le_card (Multiset.le_iff_subset S.nodup |>.mpr hsub)
  have hroots_le_deg : h.roots.card ≤ h.natDegree := Polynomial.card_roots' h
  have hdeg_le : h.natDegree ≤ max f.natDegree 1 := by
    have h1 : (f - Polynomial.X).natDegree ≤ max f.natDegree 1 := by
      calc (f - Polynomial.X).natDegree ≤ max f.natDegree Polynomial.X.natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ max f.natDegree 1 := max_le_max_left _ Polynomial.natDegree_X_le
    calc h.natDegree ≤ max (f - Polynomial.X).natDegree (Polynomial.C (b 0)).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ = max (f - Polynomial.X).natDegree 0 := by rw [Polynomial.natDegree_C]
      _ = (f - Polynomial.X).natDegree := max_eq_left (Nat.zero_le _)
      _ ≤ max f.natDegree 1 := h1
  have h2n_ge2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn1
  have h2n_le_f : 2 ^ n ≤ f.natDegree := by omega
  omega
