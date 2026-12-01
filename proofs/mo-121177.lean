import OMAStatements.S_mo_121177

open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_121177.main := by
  intro k _ n I
  dsimp only
  set A := MvPolynomial (Fin n) k ⧸ I
  constructor
  · rintro ⟨m, ⟨e⟩⟩
    have hdom : IsDomain A :=
      e.symm.toRingEquiv.toMulEquiv.isDomain (MvPolynomial (Fin m) k)
    refine ⟨(Ideal.Quotient.isDomain_iff_prime I).mp hdom, m, fun i => e (MvPolynomial.X i), ?_, ?_⟩
    · have h1 : Set.range (fun i => e (MvPolynomial.X i)) =
          e.toAlgHom '' Set.range (MvPolynomial.X : Fin m → MvPolynomial (Fin m) k) := by
        ext x; simp
      rw [h1, ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X, Algebra.map_top]
      ext x
      simp only [AlgHom.mem_range, Algebra.mem_top, iff_true]
      exact ⟨e.symm x, e.apply_symm_apply x⟩
    · rw [← e.trdeg_eq, MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_id]
  · rintro ⟨hprime, m, a, hadj, htr⟩
    haveI : I.IsPrime := hprime
    haveI : IsDomain A := Ideal.Quotient.isDomain I
    haveI : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range a)) A := by
      refine ⟨fun x => ?_⟩
      have hx : x ∈ Algebra.adjoin k (Set.range a) := hadj.symm ▸ Algebra.mem_top
      exact isAlgebraic_algebraMap (⟨x, hx⟩ : Algebra.adjoin k (Set.range a))
    have htb : IsTranscendenceBasis k a :=
      Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg k a
        (by rw [htr]; exact Cardinal.nat_lt_aleph0 m)
        (by simp [htr])
    have hinj : Function.Injective (MvPolynomial.aeval a : MvPolynomial (Fin m) k →ₐ[k] A) :=
      algebraicIndependent_iff_injective_aeval.mp htb.1
    have hsurj : Function.Surjective (MvPolynomial.aeval a : MvPolynomial (Fin m) k →ₐ[k] A) := by
      rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range]
      exact hadj
    exact ⟨m, ⟨AlgEquiv.ofBijective (MvPolynomial.aeval a) ⟨hinj, hsurj⟩⟩⟩
