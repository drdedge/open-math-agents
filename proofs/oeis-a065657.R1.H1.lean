import OMAReductions.R_oeis_a065657_R1

open OMA.S_oeis_a065657

private lemma totient_prod_primeFactors :
    ∀ m : ℕ, 0 < m →
      m.totient * (∏ p ∈ m.primeFactors, p) = m * (∏ p ∈ m.primeFactors, (p - 1)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1; simp
    · have hm_gt1 : 1 < m := by omega
      set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ m := Nat.minFac_dvd m
      set k := m.factorization p
      have hk_pos : 0 < k := hp.factorization_pos_of_dvd (by omega) hpdvd
      have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
      set r := m / p ^ k
      have hm_eq : m = p ^ k * r := (Nat.mul_div_cancel' hpk_dvd).symm
      have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 => by
        rw [hr0, mul_zero] at hm_eq
        omega
      have hnot_dvd : ¬ p ∣ r := by
        intro hpr
        have hpk1 : p ^ (k + 1) ∣ m := by
          rw [hm_eq, pow_succ]
          exact mul_dvd_mul_left (p ^ k) hpr
        have hle : k + 1 ≤ k := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpk1
        omega
      have hcop : Nat.Coprime (p ^ k) r :=
        (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left k
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
      have hr_lt : r < m := by
        rw [hm_eq]
        exact lt_mul_of_one_lt_left hr_pos hpk_gt1
      have hpf : m.primeFactors = insert p r.primeFactors := by
        rw [hm_eq, Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) (by omega),
          Nat.primeFactors_pow p (by omega), hp.primeFactors]
        ext q; simp [or_comm]
      have hp_not_mem : p ∉ r.primeFactors := by
        rw [Nat.mem_primeFactors]
        rintro ⟨_, hdvd, _⟩
        exact hnot_dvd hdvd
      have htot : m.totient = p ^ (k - 1) * (p - 1) * r.totient := by
        rw [hm_eq, Nat.totient_mul hcop, Nat.totient_prime_pow hp hk_pos]
      have hpow : p ^ (k - 1) * p = p ^ k := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      rw [hpf, Finset.prod_insert hp_not_mem, Finset.prod_insert hp_not_mem, htot]
      have ihr := ih r hr_lt hr_pos
      calc
        p ^ (k - 1) * (p - 1) * r.totient * (p * ∏ q ∈ r.primeFactors, q)
            = (p ^ (k - 1) * p) * (p - 1) * (r.totient * ∏ q ∈ r.primeFactors, q) := by ring
        _ = p ^ k * (p - 1) * (r * ∏ q ∈ r.primeFactors, (q - 1)) := by rw [hpow, ihr]
        _ = (p ^ k * r) * ((p - 1) * ∏ q ∈ r.primeFactors, (q - 1)) := by ring
        _ = m * ((p - 1) * ∏ q ∈ r.primeFactors, (q - 1)) := by rw [← hm_eq]

private lemma primeFactors_eq_of_ratio_eq {S T : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hT : ∀ p ∈ T, p.Prime)
    (heq : (∏ p ∈ S, p) * (∏ p ∈ T, (p - 1)) = (∏ p ∈ T, p) * (∏ p ∈ S, (p - 1))) :
    S = T := by
  by_contra hne
  let A := S \ T
  let B := T \ S
  let C := S ∩ T
  have hSC : S = A ∪ C := by ext x; simp [A, C]; tauto
  have hTC : T = B ∪ C := by ext x; simp [B, C]; tauto
  have hAC : Disjoint A C := Finset.disjoint_left.mpr fun x hxA hxC =>
    (Finset.mem_sdiff.mp hxA).2 (Finset.mem_inter.mp hxC).2
  have hBC : Disjoint B C := Finset.disjoint_left.mpr fun x hxB hxC =>
    (Finset.mem_sdiff.mp hxB).2 (Finset.mem_inter.mp hxC).1
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB =>
    (Finset.mem_sdiff.mp hxA).2 (Finset.mem_sdiff.mp hxB).1
  rw [hSC, hTC, Finset.prod_union hAC, Finset.prod_union hBC,
    Finset.prod_union hAC, Finset.prod_union hBC] at heq
  have hC1_pos : 0 < ∏ p ∈ C, p :=
    Finset.prod_pos fun p hp => (hS p (Finset.mem_inter.mp hp).1).pos
  have hC2_pos : 0 < ∏ p ∈ C, (p - 1) :=
    Finset.prod_pos fun p hp => Nat.sub_pos_of_lt (hS p (Finset.mem_inter.mp hp).1).one_lt
  have hC_pos : 0 < (∏ p ∈ C, p) * (∏ p ∈ C, (p - 1)) := Nat.mul_pos hC1_pos hC2_pos
  have heq' : ((∏ p ∈ A, p) * (∏ p ∈ B, (p - 1))) * ((∏ p ∈ C, p) * (∏ p ∈ C, (p - 1))) =
      ((∏ p ∈ B, p) * (∏ p ∈ A, (p - 1))) * ((∏ p ∈ C, p) * (∏ p ∈ C, (p - 1))) := by
    linarith [heq]
  have hcancel : (∏ p ∈ A, p) * (∏ p ∈ B, (p - 1)) = (∏ p ∈ B, p) * (∏ p ∈ A, (p - 1)) :=
    Nat.eq_of_mul_eq_mul_right hC_pos heq'
  have hAB_nonempty : (A ∪ B).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    ext x
    have hx := Finset.notMem_empty x
    rw [← hempty, Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff] at hx
    tauto
  let P := (A ∪ B).max' hAB_nonempty
  have hP_mem : P ∈ A ∪ B := Finset.max'_mem (A ∪ B) hAB_nonempty
  have hP_max : ∀ q ∈ A ∪ B, q ≤ P := fun q hq => Finset.le_max' (A ∪ B) q hq
  have key : ∀ (X Y : Finset ℕ),
      (∀ p ∈ X, p.Prime) → (∀ p ∈ Y, p.Prime) → Disjoint X Y →
      P ∈ X → (∀ q ∈ X, q ≤ P) →
      (∏ p ∈ X, p) * (∏ p ∈ Y, (p - 1)) = (∏ p ∈ Y, p) * (∏ p ∈ X, (p - 1)) → False := by
    intro X Y hX hY hXY hPX hXmax hXYeq
    have hPprime : P.Prime := hX P hPX
    have hPdvd_lhs : P ∣ (∏ p ∈ X, p) * (∏ p ∈ Y, (p - 1)) :=
      dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hPX) _
    rw [hXYeq] at hPdvd_lhs
    rcases hPprime.dvd_mul.mp hPdvd_lhs with h1 | h2
    · obtain ⟨q, hqY, hPq⟩ := (hPprime.prime.dvd_finsetProd_iff _).mp h1
      have hqprime : q.Prime := hY q hqY
      have hEq : P = q := (Nat.prime_dvd_prime_iff_eq hPprime hqprime).mp hPq
      subst hEq
      exact Finset.disjoint_left.mp hXY hPX hqY
    · obtain ⟨q, hqX, hPq⟩ := (hPprime.prime.dvd_finsetProd_iff _).mp h2
      have hqprime : q.Prime := hX q hqX
      have hq_le : q ≤ P := hXmax q hqX
      have hpos : 0 < q - 1 := Nat.sub_pos_of_lt hqprime.one_lt
      have hle : P ≤ q - 1 := Nat.le_of_dvd hpos hPq
      omega
  rcases Finset.mem_union.mp hP_mem with hPA | hPB
  · exact key A B (fun p hp => hS p (Finset.mem_sdiff.mp hp).1)
      (fun p hp => hT p (Finset.mem_sdiff.mp hp).1) hAB hPA
      (fun q hq => hP_max q (Finset.mem_union_left B hq)) hcancel
  · exact key B A (fun p hp => hT p (Finset.mem_sdiff.mp hp).1)
      (fun p hp => hS p (Finset.mem_sdiff.mp hp).1) hAB.symm hPB
      (fun q hq => hP_max q (Finset.mem_union_right A hq)) hcancel.symm

private lemma goldenRatio_irrational : Irrational Real.goldenRatio := by
  intro ⟨q, hq⟩
  have h5 : Irrational (Real.sqrt 5) := by
    have hp5 : Nat.Prime 5 := by norm_num
    exact hp5.irrational_sqrt
  apply h5
  refine ⟨2 * q - 1, ?_⟩
  have hgr : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
  rw [hgr] at hq
  push_cast
  linarith

theorem OMA.solution : OMA.R_oeis_a065657_R1.H1 := by
  intro r hr m hm m' hm'
  have hm_pos : 0 < m := lt_of_lt_of_le (pow_pos (by omega : 0 < 10) _) hm.1
  have hm'_pos : 0 < m' := lt_of_lt_of_le (pow_pos (by omega : 0 < 10) _) hm'.1
  have hdist_eq : OMA.S_oeis_a065657.dist m = OMA.S_oeis_a065657.dist m' :=
    le_antisymm (hm.2.2 m' hm'.1 hm'.2.1) (hm'.2.2 m hm.1 hm.2.1)
  unfold OMA.S_oeis_a065657.dist at hdist_eq
  have hrat_eq : (m : ℝ) / (m.totient : ℝ) = (m' : ℝ) / (m'.totient : ℝ) := by
    rcases abs_eq_abs.mp hdist_eq with h1 | h2
    · linarith
    · exfalso
      apply goldenRatio_irrational
      refine ⟨((m : ℚ) / (m.totient : ℚ) + (m' : ℚ) / (m'.totient : ℚ)) / 2, ?_⟩
      push_cast
      linarith
  have htm_pos : (0 : ℝ) < (m.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm_pos)
  have htm'_pos : (0 : ℝ) < (m'.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm'_pos)
  have hcrossR : (m : ℝ) * (m'.totient : ℝ) = (m' : ℝ) * (m.totient : ℝ) := by
    have := (div_eq_div_iff (ne_of_gt htm_pos) (ne_of_gt htm'_pos)).mp hrat_eq
    linarith
  have hcross : m * m'.totient = m' * m.totient := by exact_mod_cast hcrossR
  have htm := totient_prod_primeFactors m hm_pos
  have htm' := totient_prod_primeFactors m' hm'_pos
  have hprod_eq :
      (m * m'.totient) * ((∏ p ∈ m.primeFactors, p) * (∏ p ∈ m'.primeFactors, (p - 1))) =
      (m' * m.totient) * ((∏ p ∈ m'.primeFactors, p) * (∏ p ∈ m.primeFactors, (p - 1))) := by
    have h1 : m * (∏ p ∈ m.primeFactors, (p - 1)) = m.totient * (∏ p ∈ m.primeFactors, p) := htm.symm
    have h2 : m' * (∏ p ∈ m'.primeFactors, (p - 1)) = m'.totient * (∏ p ∈ m'.primeFactors, p) := htm'.symm
    calc
      (m * m'.totient) * ((∏ p ∈ m.primeFactors, p) * (∏ p ∈ m'.primeFactors, (p - 1)))
          = (m.totient * ∏ p ∈ m.primeFactors, p) * (m' * ∏ p ∈ m'.primeFactors, (p - 1)) := by
            rw [hcross]; ring
      _ = (m * ∏ p ∈ m.primeFactors, (p - 1)) * (m'.totient * ∏ p ∈ m'.primeFactors, p) := by
            rw [← h1, h2]
      _ = (m' * m.totient) * ((∏ p ∈ m'.primeFactors, p) * (∏ p ∈ m.primeFactors, (p - 1))) := by
            rw [← hcross]; ring
  rw [hcross] at hprod_eq
  have hpos_coef : 0 < m' * m.totient := Nat.mul_pos hm'_pos (Nat.totient_pos.mpr hm_pos)
  have hS_eq := Nat.eq_of_mul_eq_mul_left hpos_coef hprod_eq
  exact primeFactors_eq_of_ratio_eq
    (fun p hp => Nat.prime_of_mem_primeFactors hp)
    (fun p hp => Nat.prime_of_mem_primeFactors hp) hS_eq
