import OMAStatements.S_mo_284942

theorem OMA.solution : type_of% @OMA.S_mo_284942.main := by
  intro A _ hloc
  rw [isJacobsonRing_iff_sInf_maximal]
  intro p hp
  have hp_max : p.IsMaximal := by
    obtain ⟨m, hm_max, hpm⟩ := Ideal.exists_le_maximal p hp.ne_top
    have : m.IsPrime := hm_max.isPrime
    have hjac : IsJacobsonRing (Localization.AtPrime m) := hloc m
    let f : A →+* Localization.AtPrime m := algebraMap A (Localization.AtPrime m)
    have hdisj : Disjoint (m.primeCompl : Set A) (p : Set A) := by
      rw [Set.disjoint_left]
      intro x hxm hxp
      exact hxm (hpm hxp)
    have hP_prime : (Ideal.map f p).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl (Localization.AtPrime m) p hp hdisj
    obtain ⟨M, hM, hP_eq⟩ := (isJacobsonRing_iff_sInf_maximal.mp hjac) hP_prime
    have hle1 : Ideal.map f p ≤ IsLocalRing.maximalIdeal (Localization.AtPrime m) :=
      IsLocalRing.le_maximalIdeal hP_prime.ne_top
    have hle2 : IsLocalRing.maximalIdeal (Localization.AtPrime m) ≤ Ideal.map f p := by
      rw [hP_eq]
      apply le_sInf
      intro J hJ
      rcases hM J hJ with hJmax | rfl
      · exact (IsLocalRing.eq_maximalIdeal hJmax).ge
      · exact le_top
    have hPM : Ideal.map f p = IsLocalRing.maximalIdeal (Localization.AtPrime m) :=
      le_antisymm hle1 hle2
    have hp_comap : Ideal.comap f (Ideal.map f p) = p :=
      IsLocalization.comap_map_of_isPrime_disjoint m.primeCompl (Localization.AtPrime m) hp hdisj
    have hm_comap : Ideal.comap f (IsLocalRing.maximalIdeal (Localization.AtPrime m)) = m :=
      Localization.AtPrime.comap_maximalIdeal
    have hpm_eq : p = m := by
      rw [← hp_comap, hPM, hm_comap]
    rw [hpm_eq]
    exact hm_max
  exact ⟨{p}, fun J hJ => Or.inl (by rwa [Set.mem_singleton_iff.mp hJ]), (sInf_singleton).symm⟩
