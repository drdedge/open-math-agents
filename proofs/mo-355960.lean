import OMAStatements.S_mo_355960

open OMA.S_mo_355960

theorem OMA.solution : type_of% @OMA.S_mo_355960.main := by
  intro m n A b
  constructor
  · intro hinf
    let e : ℕ ↪ solutionSet m n A b := hinf.natEmbedding
    let seq : ℕ → Fin n → ℤ := fun k => (e k).1
    have hseq_feas : ∀ k, Feasible m n A b (seq k) := fun k => (e k).2
    have hseq_inj : Function.Injective seq := fun k₁ k₂ h =>
      e.injective (Subtype.ext h)
    let slack : ℕ → Fin m → ℕ := fun k i => (b i - A.mulVec (seq k) i).toNat
    have hslack_cast : ∀ k i, (slack k i : ℤ) = b i - A.mulVec (seq k) i := by
      intro k i
      have hle : A.mulVec (seq k) i ≤ b i := hseq_feas k i
      exact Int.toNat_of_nonneg (sub_nonneg.mpr hle)
    have hwqo : WellQuasiOrdered (· ≤ · : (Fin m → ℕ) → (Fin m → ℕ) → Prop) :=
      wellQuasiOrdered_le
    obtain ⟨p, q, hpq, hle⟩ := hwqo slack
    refine ⟨seq p, hseq_feas p, seq q - seq p, ?_, ?_⟩
    · intro hv0
      have heq : seq q = seq p := sub_eq_zero.mp hv0
      exact (ne_of_lt hpq) (hseq_inj heq).symm
    · intro i
      have hi : slack p i ≤ slack q i := hle i
      have hiZ : (slack p i : ℤ) ≤ (slack q i : ℤ) := Int.ofNat_le.mpr hi
      rw [hslack_cast p i, hslack_cast q i] at hiZ
      have hlin : A.mulVec (seq q - seq p) i = A.mulVec (seq q) i - A.mulVec (seq p) i := by
        rw [Matrix.mulVec_sub, Pi.sub_apply]
      linarith
  · rintro ⟨x, hx, v, hv0, hvle⟩
    let f : ℕ → Fin n → ℤ := fun k => x + (k : ℤ) • v
    have hf_mem : ∀ k, f k ∈ solutionSet m n A b := by
      intro k i
      simp only [f, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : A.mulVec x i ≤ b i := hx i
      have h2 : (k : ℤ) * A.mulVec v i ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) (hvle i)
      linarith
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ h
      have hdiff : ((k₁ : ℤ) - (k₂ : ℤ)) • v = 0 := by
        have h1 : (k₁ : ℤ) • v = (k₂ : ℤ) • v := add_left_cancel h
        rw [sub_smul, h1, sub_self]
      have hne : ∃ j, v j ≠ 0 := by
        by_contra hall
        push_neg at hall
        exact hv0 (funext hall)
      obtain ⟨j, hj⟩ := hne
      have hj0 := congrFun hdiff j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj0
      rcases mul_eq_zero.mp hj0 with hk | hvj
      · exact Int.ofNat.inj (sub_eq_zero.mp hk)
      · exact absurd hvj hj
    exact Set.infinite_of_injective_forall_mem hf_inj hf_mem
