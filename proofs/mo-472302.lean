import OMAStatements.S_mo_472302
import Mathlib

open Polynomial MvPolynomial

namespace OMA_mo_472302

private lemma finite_zeros_of_finite_deriv_zeros {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hD : Set.Finite {t : ℝ | deriv g t = 0}) :
    Set.Finite {t : ℝ | g t = 0} := by
  by_contra hinf
  have hS : Set.Infinite {t : ℝ | g t = 0} := hinf
  set N := hD.toFinset.card + 2
  obtain ⟨F, hFsub, hFcard⟩ := hS.exists_subset_card_eq N
  let emb : Fin N ↪o ℝ := F.orderEmbOfFin hFcard
  have hemb_zero : ∀ i : Fin N, g (emb i) = 0 := fun i =>
    hFsub (F.orderEmbOfFin_mem hFcard i)
  have hrolle : ∀ i : Fin (N - 1),
      ∃ y : ℝ, emb ⟨i.val, by omega⟩ < y ∧ y < emb ⟨i.val + 1, by omega⟩ ∧ deriv g y = 0 := by
    intro i
    have hlt : emb ⟨i.val, by omega⟩ < emb ⟨i.val + 1, by omega⟩ :=
      emb.strictMono (show (⟨i.val, by omega⟩ : Fin N) < ⟨i.val + 1, by omega⟩ by
        simp [Fin.lt_def])
    have heq : g (emb ⟨i.val, by omega⟩) = g (emb ⟨i.val + 1, by omega⟩) := by
      rw [hemb_zero, hemb_zero]
    obtain ⟨y, hy, hdy⟩ := exists_deriv_eq_zero hlt hg.continuous.continuousOn heq
    exact ⟨y, hy.1, hy.2, hdy⟩
  choose y hy_lo hy_hi hy_deriv using hrolle
  have hy_mem : ∀ i : Fin (N - 1), y i ∈ hD.toFinset := fun i =>
    hD.mem_toFinset.mpr (hy_deriv i)
  have hy_inj : Function.Injective y := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : emb ⟨i.val + 1, by omega⟩ ≤ emb ⟨j.val, by omega⟩ :=
        emb.monotone (show (⟨i.val + 1, by omega⟩ : Fin N) ≤ ⟨j.val, by omega⟩ by
          simp [Fin.le_def]; omega)
      linarith [hy_hi i, hy_lo j]
    · have hle : emb ⟨j.val + 1, by omega⟩ ≤ emb ⟨i.val, by omega⟩ :=
        emb.monotone (show (⟨j.val + 1, by omega⟩ : Fin N) ≤ ⟨i.val, by omega⟩ by
          simp [Fin.le_def]; omega)
      linarith [hy_hi j, hy_lo i]
  have hcard : Fintype.card (Fin (N - 1)) ≤ hD.toFinset.card := by
    let f : Fin (N - 1) → hD.toFinset := fun i => ⟨y i, hy_mem i⟩
    have hf_inj : Function.Injective f := fun i j h => hy_inj (congrArg Subtype.val h)
    simpa using Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_fin] at hcard
  omega

private noncomputable def diffOp (r : ℝ) (p : Polynomial ℝ) : Polynomial ℝ :=
  p.derivative + Polynomial.C r * p

private lemma diffOp_ne_zero {r : ℝ} (hr : r ≠ 0) {p : Polynomial ℝ} (hp : p ≠ 0) :
    diffOp r p ≠ 0 := by
  intro h0
  have hdeg_Crp : (Polynomial.C r * p).natDegree = p.natDegree :=
    Polynomial.natDegree_C_mul hr
  by_cases hd : p.natDegree = 0
  · have hdp : p.derivative = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.derivative_C]
    rw [diffOp, hdp, zero_add] at h0
    have hmul : Polynomial.C r ≠ 0 := Polynomial.C_ne_zero.mpr hr
    exact hp ((mul_eq_zero.mp h0).resolve_left hmul)
  · have hlt : p.derivative.natDegree < (Polynomial.C r * p).natDegree := by
      rw [hdeg_Crp]
      exact Polynomial.natDegree_derivative_lt hd
    have hdeg_sum : (diffOp r p).natDegree = p.natDegree := by
      rw [diffOp, Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, hdeg_Crp]
    rw [h0, Polynomial.natDegree_zero] at hdeg_sum
    exact hd hdeg_sum.symm

private lemma iterate_diffOp_ne_zero {r : ℝ} (hr : r ≠ 0) (k : ℕ) {p : Polynomial ℝ} (hp : p ≠ 0) :
    (diffOp r)^[k] p ≠ 0 := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact diffOp_ne_zero hr ih

private lemma hasDerivAt_poly_mul_exp (r : ℝ) (p : Polynomial ℝ) (t : ℝ) :
    HasDerivAt (fun x => p.eval x * Real.exp (r * x))
      ((diffOp r p).eval t * Real.exp (r * t)) t := by
  have hp : HasDerivAt (fun x => p.eval x) (p.derivative.eval t) t := p.hasDerivAt t
  have hexp : HasDerivAt (fun x => Real.exp (r * x)) (Real.exp (r * t) * r) t := by
    have hmul : HasDerivAt (fun x => r * x) r t := by
      simpa using (hasDerivAt_id t).const_mul r
    simpa [mul_comm] using hmul.exp
  have hprod := hp.mul hexp
  refine hprod.congr_deriv ?_
  simp only [diffOp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  ring

private lemma finite_zeros_poly_exp_sum :
    ∀ (m : ℕ) (a : Fin m → ℝ) (c : Fin m → Polynomial ℝ),
      StrictMono a → (∃ j : Fin m, c j ≠ 0) →
      Set.Finite {t : ℝ | ∑ j : Fin m, (c j).eval t * Real.exp (a j * t) = 0}
  | 0, _, _, _, ⟨j, _⟩ => Fin.elim0 j
  | m + 1, a, c, ha, ⟨j₀, hj₀⟩ => by
    by_cases hc0 : c 0 = 0
    · have hj_ne : j₀ ≠ 0 := fun h => hj₀ (h ▸ hc0)
      obtain ⟨j₁, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj_ne
      have hsub := finite_zeros_poly_exp_sum m (fun j => a j.succ) (fun j => c j.succ)
        (fun i j hij => ha (Fin.succ_lt_succ_iff.mpr hij)) ⟨j₁, hj₀⟩
      convert hsub using 1
      ext t
      simp [Fin.sum_univ_succ, hc0]
    · by_cases hall : ∀ j : Fin m, c j.succ = 0
      · have hfin : Set.Finite {t : ℝ | (c 0).eval t = 0} :=
          Polynomial.finite_setOf_isRoot hc0
        convert hfin using 1
        ext t
        simp [Fin.sum_univ_succ, hall, (Real.exp_pos _).ne']
      · push_neg at hall
        obtain ⟨j₁, hj₁⟩ := hall
        let b : Fin m → ℝ := fun j => a j.succ - a 0
        have hb_pos : ∀ j : Fin m, 0 < b j := fun j =>
          sub_pos.mpr (ha (Fin.succ_pos j))
        have hb_mono : StrictMono b := fun i j hij =>
          sub_lt_sub_right (ha (Fin.succ_lt_succ_iff.mpr hij)) (a 0)
        have heq_set : {t : ℝ | ∑ j : Fin (m + 1), (c j).eval t * Real.exp (a j * t) = 0} =
            {t : ℝ | (c 0).eval t + ∑ j : Fin m, (c j.succ).eval t * Real.exp (b j * t) = 0} := by
          ext t
          simp only [Set.mem_setOf_eq, Fin.sum_univ_succ]
          constructor
          · intro h
            have hmul := congrArg (· * Real.exp (-(a 0 * t))) h
            simp only [zero_mul, add_mul, Finset.sum_mul] at hmul
            rw [← hmul]
            congr 1
            · rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
            · apply Finset.sum_congr rfl; intro j _
              rw [mul_assoc, ← Real.exp_add]
              congr 2; dsimp only [b]; ring
          · intro h
            have hmul := congrArg (· * Real.exp (a 0 * t)) h
            simp only [zero_mul, add_mul, Finset.sum_mul] at hmul
            rw [← hmul]
            congr 1
            apply Finset.sum_congr rfl; intro j _
            rw [mul_assoc, ← Real.exp_add]
            congr 2; dsimp only [b]; ring
        rw [heq_set]
        have hiter : ∀ (k : ℕ) (p : Polynomial ℝ) (q : Fin m → Polynomial ℝ),
            Set.Finite {t : ℝ | (Polynomial.derivative^[k] p).eval t +
              ∑ j : Fin m, ((diffOp (b j))^[k] (q j)).eval t * Real.exp (b j * t) = 0} →
            Set.Finite {t : ℝ | p.eval t +
              ∑ j : Fin m, (q j).eval t * Real.exp (b j * t) = 0} := by
          intro k
          induction k with
          | zero => intro p q h; simpa using h
          | succ k ih =>
            intro p q h
            apply finite_zeros_of_finite_deriv_zeros
            · refine (p.differentiable).add ?_
              refine Differentiable.fun_sum fun j _ => ?_
              exact (q j).differentiable.mul (Real.differentiable_exp.comp (differentiable_id.const_mul (b j)))
            · have hderiv : ∀ t : ℝ,
                  deriv (fun x => p.eval x + ∑ j : Fin m, (q j).eval x * Real.exp (b j * x)) t =
                  p.derivative.eval t + ∑ j : Fin m, (diffOp (b j) (q j)).eval t * Real.exp (b j * t) := by
                intro t
                have h1 : HasDerivAt (fun x => p.eval x) (p.derivative.eval t) t := p.hasDerivAt t
                have h2 : HasDerivAt (fun x => ∑ j : Fin m, (q j).eval x * Real.exp (b j * x))
                    (∑ j : Fin m, (diffOp (b j) (q j)).eval t * Real.exp (b j * t)) t := by
                  simpa using HasDerivAt.fun_sum (u := Finset.univ)
                    (fun j _ => hasDerivAt_poly_mul_exp (b j) (q j) t)
                exact (h1.add h2).deriv
              simp_rw [hderiv]
              apply ih p.derivative (fun j => diffOp (b j) (q j))
              simpa only [Function.iterate_succ_apply] using h
        apply hiter ((c 0).natDegree + 1) (c 0) (fun j => c j.succ)
        have hzero : Polynomial.derivative^[((c 0).natDegree + 1)] (c 0) = 0 :=
          Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _)
        simp only [hzero, Polynomial.eval_zero, zero_add]
        exact finite_zeros_poly_exp_sum m b (fun j => (diffOp (b j))^[((c 0).natDegree + 1)] (c j.succ))
          hb_mono ⟨j₁, iterate_diffOp_ne_zero (hb_pos j₁).ne' _ hj₁⟩

private lemma coord_le_totalDegree {P : MvPolynomial (Fin 2) ℚ} {e : Fin 2 →₀ ℕ}
    (he : e ∈ P.support) (i : Fin 2) : e i ≤ P.totalDegree := by
  have h1 : e.sum (fun _ k => k) ≤ P.totalDegree := MvPolynomial.le_totalDegree he
  have h2 : e i ≤ e.sum (fun _ k => k) := by
    rw [Finsupp.sum]
    by_cases hi : i ∈ e.support
    · exact Finset.single_le_sum (f := fun j => e j) (fun _ _ => Nat.zero_le _) hi
    · rw [Finsupp.notMem_support_iff.mp hi]
      exact Nat.zero_le _
  exact le_trans h2 h1

private lemma finite_zeros_mvpoly (P : MvPolynomial (Fin 2) ℚ) (hP : P ≠ 0) :
    Set.Finite {t : ℝ | 0 < t ∧ MvPolynomial.aeval (![(2 : ℝ) ^ t, t⁻¹]) P = 0} := by
  let d := P.totalDegree
  let m := d + 1
  let a : Fin m → ℝ := fun j => (j.val : ℝ) * Real.log 2
  have ha : StrictMono a := by
    intro i j hij
    dsimp only [a]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (Real.log_pos (by norm_num))
  let c : Fin m → Polynomial ℝ := fun j =>
    ∑ e ∈ P.support.filter (fun e => e 0 = j.val),
      Polynomial.C ((MvPolynomial.coeff e P : ℚ) : ℝ) * Polynomial.X ^ (d - e 1)
  have hne : ∃ j : Fin m, c j ≠ 0 := by
    have hsup : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
    obtain ⟨e₀, he₀⟩ := hsup
    have he0_le : e₀ 0 ≤ d := coord_le_totalDegree he₀ 0
    have he1_le : e₀ 1 ≤ d := coord_le_totalDegree he₀ 1
    refine ⟨⟨e₀ 0, Nat.lt_succ_of_le he0_le⟩, ?_⟩
    intro hc0
    have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff (d - e₀ 1)) hc0
    simp only [c, Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hcoeff
    have hsum_eq : ∑ x ∈ P.support.filter (fun e => e 0 = e₀ 0),
        (if d - e₀ 1 = d - x 1 then ((MvPolynomial.coeff x P : ℚ) : ℝ) else 0) =
        ((MvPolynomial.coeff e₀ P : ℚ) : ℝ) := by
      rw [Finset.sum_eq_single e₀]
      · simp
      · intro e he hne_e
        rw [Finset.mem_filter] at he
        have he1 : e 1 ≤ d := coord_le_totalDegree he.1 1
        split_ifs with hdeg
        · exfalso
          apply hne_e
          ext i
          fin_cases i
          · exact he.2
          · change e 1 = e₀ 1; omega
        · rfl
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨he₀, rfl⟩)
    rw [hsum_eq] at hcoeff
    have hnz : MvPolynomial.coeff e₀ P ≠ 0 := MvPolynomial.mem_support_iff.mp he₀
    exact hnz (Rat.cast_eq_zero.mp hcoeff)
  have hsub : {t : ℝ | 0 < t ∧ MvPolynomial.aeval (![(2 : ℝ) ^ t, t⁻¹]) P = 0} ⊆
      {t : ℝ | ∑ j : Fin m, (c j).eval t * Real.exp (a j * t) = 0} := by
    intro t ⟨ht, heval⟩
    simp only [Set.mem_setOf_eq]
    have htd : t ^ d * MvPolynomial.aeval (![(2 : ℝ) ^ t, t⁻¹]) P = 0 := by
      rw [heval, mul_zero]
    rw [← htd, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    rw [Finset.mul_sum]
    have hexp_eq : ∀ e ∈ P.support,
        t ^ d * ((algebraMap ℚ ℝ) (MvPolynomial.coeff e P) * ∏ i : Fin 2, (![(2 : ℝ) ^ t, t⁻¹] i) ^ e i) =
        (((MvPolynomial.coeff e P : ℚ) : ℝ) * t ^ (d - e 1)) * Real.exp (((e 0 : ℝ) * Real.log 2) * t) := by
      intro e he
      have he1 : e 1 ≤ d := coord_le_totalDegree he 1
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eq_ratCast]
      have h2t : ((2 : ℝ) ^ t) ^ e 0 = Real.exp (((e 0 : ℝ) * Real.log 2) * t) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
        congr 1; ring
      have htinv : t ^ d * (t⁻¹) ^ e 1 = t ^ (d - e 1) := by
        rw [inv_pow, ← pow_sub₀ t ht.ne' he1]
      rw [h2t]
      calc t ^ d * (((MvPolynomial.coeff e P : ℚ) : ℝ) * (Real.exp (((e 0 : ℝ) * Real.log 2) * t) * (t⁻¹) ^ e 1))
          = ((MvPolynomial.coeff e P : ℚ) : ℝ) * (t ^ d * (t⁻¹) ^ e 1) * Real.exp (((e 0 : ℝ) * Real.log 2) * t) := by ring
        _ = ((MvPolynomial.coeff e P : ℚ) : ℝ) * t ^ (d - e 1) * Real.exp (((e 0 : ℝ) * Real.log 2) * t) := by rw [htinv]
    rw [Finset.sum_congr rfl hexp_eq]
    have hpart : ∀ j : Fin m,
        (c j).eval t * Real.exp (a j * t) =
        ∑ e ∈ P.support.filter (fun e => e 0 = j.val),
          (((MvPolynomial.coeff e P : ℚ) : ℝ) * t ^ (d - e 1)) * Real.exp (((e 0 : ℝ) * Real.log 2) * t) := by
      intro j
      simp only [c, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [(Finset.mem_filter.mp he).2]
    simp_rw [hpart]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      constructor
      · intro ⟨_, he, _⟩; exact he
      · intro he
        have he0 : e 0 ≤ d := coord_le_totalDegree he 0
        exact ⟨⟨e 0, Nat.lt_succ_of_le he0⟩, he, rfl⟩
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e hi hj
      exact hij (Fin.ext ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))
  exact (finite_zeros_poly_exp_sum m a c ha hne).subset hsub

private lemma not_countable_Ioi_zero : ¬ (Set.Ioi (0 : ℝ)).Countable := by
  intro hc
  have hneg : (Set.Iio (0 : ℝ)).Countable := by
    have heq : Set.Iio (0 : ℝ) = (fun x : ℝ => -x) '' Set.Ioi (0 : ℝ) := by
      ext x
      simp only [Set.mem_Iio, Set.mem_image, Set.mem_Ioi]
      exact ⟨fun hx => ⟨-x, neg_pos.mpr hx, neg_neg x⟩, fun ⟨y, hy, hyx⟩ => by linarith⟩
    rw [heq]
    exact hc.image _
  have huniv : (Set.univ : Set ℝ).Countable := by
    have heq : (Set.univ : Set ℝ) = Set.Ioi (0 : ℝ) ∪ ({0} ∪ Set.Iio (0 : ℝ)) := by
      ext x
      simp only [Set.mem_univ, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff, Set.mem_Iio,
        true_iff]
      rcases lt_trichotomy x 0 with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    rw [heq]
    exact hc.union ((Set.countable_singleton 0).union hneg)
  exact Cardinal.not_countable_real huniv

end OMA_mo_472302

theorem OMA.solution : type_of% @OMA.S_mo_472302.main := by
  haveI : Countable (MvPolynomial (Fin 2) ℚ) := by
    let φ : MvPolynomial (Fin 2) ℚ → ((Fin 2 →₀ ℕ) →₀ ℚ) := fun P =>
      Finsupp.onFinset P.support (fun e => MvPolynomial.coeff e P) (fun _ h => MvPolynomial.mem_support_iff.mpr h)
    have hφ : Function.Injective φ := fun P Q h => by
      ext e
      exact congrArg (fun f => f e) h
    exact hφ.countable
  let Bad : Set ℝ :=
    ⋃ P : {P : MvPolynomial (Fin 2) ℚ // P ≠ 0},
      {t : ℝ | 0 < t ∧ MvPolynomial.aeval (![(2 : ℝ) ^ t, t⁻¹]) P.1 = 0}
  have hBad : Bad.Countable :=
    Set.countable_iUnion fun P => (OMA_mo_472302.finite_zeros_mvpoly P.1 P.2).countable
  have hex : ∃ t ∈ Set.Ioi (0 : ℝ), t ∉ Bad := by
    by_contra h
    push Not at h
    exact OMA_mo_472302.not_countable_Ioi_zero (hBad.mono h)
  obtain ⟨t, ht, ht_not_bad⟩ := hex
  have ht_pos : 0 < t := ht
  let α : ℝ := (2 : ℝ) ^ t
  let β : ℝ := t⁻¹
  have hind : AlgebraicIndependent ℚ (![α, β] : Fin 2 → ℝ) := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra hne
    exact ht_not_bad (Set.mem_iUnion.mpr ⟨⟨P, hne⟩, ht_pos, hP⟩)
  have hα_irr : Irrational α := by
    rintro ⟨q, hq⟩
    have hP : MvPolynomial.aeval (![α, β] : Fin 2 → ℝ)
        (MvPolynomial.X 0 - MvPolynomial.C q) = 0 := by
      simp [hq]
    have h0 := algebraicIndependent_iff.mp hind _ hP
    have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 1 := by
      intro h; simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    have hc := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 2) 1)) h0
    simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne0] at hc
  have hβ_irr : Irrational β := by
    rintro ⟨q, hq⟩
    have hP : MvPolynomial.aeval (![α, β] : Fin 2 → ℝ)
        (MvPolynomial.X 1 - MvPolynomial.C q) = 0 := by
      simp [hq]
    have h0 := algebraicIndependent_iff.mp hind _ hP
    have hne1 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (1 : Fin 2) 1 := by
      intro h; simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    have hc := congrArg (MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 1)) h0
    simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne1] at hc
  refine ⟨α, β, Real.rpow_pos_of_pos (by norm_num) t, hα_irr, hβ_irr, hind, 2, ?_⟩
  dsimp only [α, β]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv_cancel₀ ht_pos.ne', Real.rpow_one]
  norm_num
