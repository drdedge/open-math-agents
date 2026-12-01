import OMAStatements.S_mo_299100

open scoped ComplexOrder
open OMA.S_mo_299100

private lemma inner_re_eq_sum_eigenvalues {n : ℕ}
    {T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)}
    (hT : T.IsSymmetric) (v : EuclideanSpace ℂ (Fin n)) :
    (inner ℂ v (T v)).re =
      ∑ j : Fin n, hT.eigenvalues (by simp) j * ‖(hT.eigenvectorBasis (by simp)).repr v j‖ ^ 2 := by
  let b := hT.eigenvectorBasis (by simp : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n)
  have h1 : inner ℂ v (T v) = inner ℂ (b.repr v) (b.repr (T v)) :=
    (b.repr.inner_map_map v (T v)).symm
  rw [h1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hrep : b.repr (T v) j = (hT.eigenvalues (by simp) j : ℂ) * b.repr v j :=
    hT.eigenvectorBasis_apply_self_apply (by simp) v j
  simp only [Pi.star_apply, hrep]
  have hprod : ((hT.eigenvalues (by simp) j : ℂ) * b.repr v j) * star (b.repr v j) =
      (hT.eigenvalues (by simp) j : ℂ) * (b.repr v j * star (b.repr v j)) := by ring
  rw [hprod]
  have hns : b.repr v j * star (b.repr v j) = ((‖b.repr v j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hns, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma norm_sq_apply_eq_sum_eigenvalues {n : ℕ}
    {T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)}
    (hT : T.IsSymmetric) (v : EuclideanSpace ℂ (Fin n)) :
    ‖T v‖ ^ 2 =
      ∑ j : Fin n, (hT.eigenvalues (by simp) j) ^ 2 * ‖(hT.eigenvectorBasis (by simp)).repr v j‖ ^ 2 := by
  let b := hT.eigenvectorBasis (by simp : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n)
  have hnorm : ‖T v‖ = ‖b.repr (T v)‖ := (b.repr.norm_map (T v)).symm
  rw [hnorm, EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro j _
  have hrep : b.repr (T v) j = (hT.eigenvalues (by simp) j : ℂ) * b.repr v j :=
    hT.eigenvectorBasis_apply_self_apply (by simp) v j
  rw [hrep, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma norm_sq_eq_sum_repr {n : ℕ}
    {T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)}
    (hT : T.IsSymmetric) (v : EuclideanSpace ℂ (Fin n)) :
    ‖v‖ ^ 2 = ∑ j : Fin n, ‖(hT.eigenvectorBasis (by simp)).repr v j‖ ^ 2 := by
  let b := hT.eigenvectorBasis (by simp : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n)
  have hnorm : ‖v‖ = ‖b.repr v‖ := (b.repr.norm_map v).symm
  rw [hnorm, EuclideanSpace.norm_sq_eq]

private lemma exists_nonzero_inter {n : ℕ}
    (b₁ b₂ : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (i : Fin n) :
    ∃ v : EuclideanSpace ℂ (Fin n), v ≠ 0 ∧
      (∀ j : Fin n, i < j → b₁.repr v j = 0) ∧
      (∀ j : Fin n, j < i → b₂.repr v j = 0) := by
  let U : Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
    Submodule.span ℂ (b₁ '' {j : Fin n | j ≤ i})
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
    Submodule.span ℂ (b₂ '' {j : Fin n | i ≤ j})
  have hU_rank : Module.finrank ℂ U = i.val + 1 := by
    have hli : LinearIndependent ℂ (fun j : {j : Fin n // j ≤ i} => b₁ j.val) :=
      b₁.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have hrange : Set.range (fun j : {j : Fin n // j ≤ i} => b₁ j.val) = b₁ '' {j : Fin n | j ≤ i} := by
      ext x; simp
    rw [show U = Submodule.span ℂ (Set.range fun j : {j : Fin n // j ≤ i} => b₁ j.val) by
      simp [U, hrange]]
    rw [finrank_span_eq_card hli]
    have hcard : Fintype.card {j : Fin n // j ≤ i} = (Finset.Iic i).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun j => by simp)
    rw [hcard, Fin.card_Iic]
  have hW_rank : Module.finrank ℂ W = n - i.val := by
    have hli : LinearIndependent ℂ (fun j : {j : Fin n // i ≤ j} => b₂ j.val) :=
      b₂.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have hrange : Set.range (fun j : {j : Fin n // i ≤ j} => b₂ j.val) = b₂ '' {j : Fin n | i ≤ j} := by
      ext x; simp
    rw [show W = Submodule.span ℂ (Set.range fun j : {j : Fin n // i ≤ j} => b₂ j.val) by
      simp [W, hrange]]
    rw [finrank_span_eq_card hli]
    have hcard : Fintype.card {j : Fin n // i ≤ j} = (Finset.Ici i).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun j => by simp)
    rw [hcard, Fin.card_Ici]
  have hinf_pos : 0 < Module.finrank ℂ (U ⊓ W : Submodule ℂ (EuclideanSpace ℂ (Fin n))) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
    have hsup : Module.finrank ℂ (U ⊔ W : Submodule ℂ (EuclideanSpace ℂ (Fin n))) ≤ n := by
      have := Submodule.finrank_le (U ⊔ W)
      simpa using this
    omega
  obtain ⟨⟨v, hv⟩, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hinf_pos
  have hv_ne : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  refine ⟨v, hv_ne, ?_, ?_⟩
  · intro j hj
    have hvU : v ∈ U := hv.1
    rw [Submodule.mem_span_image_iff_exists_fun] at hvU
    -- Use linearity of repr
    have hrepr_zero : ∀ w ∈ U, b₁.repr w j = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨k, hk, rfl⟩
        rw [b₁.repr_self, EuclideanSpace.single_apply, if_neg (ne_of_gt (lt_of_le_of_lt hk hj))]
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro c x _ hx; simp [hx]
    exact hrepr_zero v hv.1
  · intro j hj
    have hrepr_zero : ∀ w ∈ W, b₂.repr w j = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨k, hk, rfl⟩
        rw [b₂.repr_self, EuclideanSpace.single_apply, if_neg (ne_of_lt (lt_of_lt_of_le hj hk))]
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro c x _ hx; simp [hx]
    exact hrepr_zero v hv.2

theorem OMA.solution : type_of% @OMA.S_mo_299100.main := by
  intro n _ A hA d hd
  have hB : (augmented A d).IsHermitian := by
    unfold augmented
    have hD : (Matrix.diagonal (fun i : Fin n => (d i : ℂ))).IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have hADA : (A * Matrix.diagonal (fun i : Fin n => (d i : ℂ)) * A).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hA.isHermitian.eq, hD.eq, Matrix.mul_assoc]
    exact hA.isHermitian.add hADA
  refine ⟨hB, fun i => ?_⟩
  let TA := Matrix.toEuclideanLin A
  let TB := Matrix.toEuclideanLin (augmented A d)
  have hTA : TA.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  have hTB : TB.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  let a := orderedEigenvalues hA.isHermitian
  let b := orderedEigenvalues hB
  let dMin := Finset.univ.inf' Finset.univ_nonempty d
  let dMax := Finset.univ.sup' Finset.univ_nonempty d
  have hdMin_pos : 0 < dMin := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
    rw [show dMin = d k from hk]
    exact hd k
  have hdMax_pos : 0 < dMax := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
    rw [show dMax = d k from hk]
    exact hd k
  have ha_pos : ∀ j : Fin n, 0 < a j := by
    intro j
    let u := hTA.eigenvectorBasis (by simp) j
    have hu_ne : u ≠ 0 := by
      intro h0
      have hn1 : ‖u‖ = 1 := (hTA.eigenvectorBasis (by simp)).orthonormal.1 j
      rw [h0, norm_zero] at hn1
      norm_num at hn1
    have hpos := hA.re_dotProduct_pos (x := u.ofLp) (by
      intro h0; exact hu_ne (WithLp.ofLp_injective 2 h0))
    have hinner : (inner ℂ u (TA u)).re = a j := by
      rw [hTA.apply_eigenvectorBasis (by simp) j, inner_smul_right]
      have h1 : inner ℂ u u = 1 := by
        rw [inner_self_eq_norm_sq_to_K, (hTA.eigenvectorBasis (by simp)).orthonormal.1 j]; simp
      rw [h1, mul_one]
      simp [a, orderedEigenvalues, TA]
    have hdot : (star u.ofLp ⬝ᵥ A.mulVec u.ofLp).re = (inner ℂ u (TA u)).re := by
      congr 1
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    have hpos' : 0 < (star u.ofLp ⬝ᵥ A.mulVec u.ofLp).re := by simpa using hpos
    linarith
  have hform : ∀ v : EuclideanSpace ℂ (Fin n),
      (inner ℂ v (TB v)).re = (inner ℂ v (TA v)).re +
        ∑ k : Fin n, d k * ‖(TA v) k‖ ^ 2 := by
    intro v
    have hTBv : TB v = TA v + Matrix.toEuclideanLin (A * Matrix.diagonal (fun k => (d k : ℂ)) * A) v := by
      simp [TB, TA, augmented, map_add]
    rw [hTBv, inner_add_right, Complex.add_re]
    congr 1
    have hsym : inner ℂ v (Matrix.toEuclideanLin (A * Matrix.diagonal (fun k => (d k : ℂ)) * A) v) =
        inner ℂ (TA v) (Matrix.toEuclideanLin (Matrix.diagonal (fun k => (d k : ℂ))) (TA v)) := by
      have hcomp : Matrix.toEuclideanLin (A * Matrix.diagonal (fun k => (d k : ℂ)) * A) v =
          TA (Matrix.toEuclideanLin (Matrix.diagonal (fun k => (d k : ℂ))) (TA v)) := by
        simp only [TA, Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hcomp, ← hTA v _]
    rw [hsym, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hdiag : (Matrix.toEuclideanLin (Matrix.diagonal (fun k => (d k : ℂ))) (TA v)) k =
        (d k : ℂ) * (TA v) k := by
      simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_diagonal]
    rw [hdiag, Pi.star_apply]
    have hprod : ((d k : ℂ) * (TA v) k) * star ((TA v) k) =
        (d k : ℂ) * ((TA v) k * star ((TA v) k)) := by ring
    rw [hprod]
    have hns : (TA v) k * star ((TA v) k) = ((‖(TA v) k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hns, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hquad_bounds : ∀ v : EuclideanSpace ℂ (Fin n),
      (inner ℂ v (TA v)).re + dMin * ‖TA v‖ ^ 2 ≤ (inner ℂ v (TB v)).re ∧
      (inner ℂ v (TB v)).re ≤ (inner ℂ v (TA v)).re + dMax * ‖TA v‖ ^ 2 := by
    intro v
    rw [hform v, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.mul_sum]
    constructor
    · gcongr with k _
      exact Finset.inf'_le d (Finset.mem_univ k)
    · gcongr with k _
      exact Finset.le_sup' d (Finset.mem_univ k)
  constructor
  · obtain ⟨v, hv_ne, hvA, hvB⟩ := exists_nonzero_inter
      (hTA.eigenvectorBasis (by simp)) (hTB.eigenvectorBasis (by simp)) i
    have hv_norm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    have hlow : (a i + dMin * a i ^ 2) * ‖v‖ ^ 2 ≤ (inner ℂ v (TA v)).re + dMin * ‖TA v‖ ^ 2 := by
      rw [norm_sq_eq_sum_repr hTA v, inner_re_eq_sum_eigenvalues hTA v,
        norm_sq_apply_eq_sum_eigenvalues hTA v, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      by_cases hji : j ≤ i
      · have hle : a i ≤ a j := hTA.eigenvalues_antitone (by simp) hji
        have hai : 0 < a i := ha_pos i
        have hsq : a i ^ 2 ≤ a j ^ 2 := by nlinarith
        have hcoeff : a i + dMin * a i ^ 2 ≤ a j + dMin * a j ^ 2 := by nlinarith
        have hnn : 0 ≤ ‖(hTA.eigenvectorBasis (by simp)).repr v j‖ ^ 2 := sq_nonneg _
        change (a i + dMin * a i ^ 2) * ‖(hTA.eigenvectorBasis (by simp)).repr v j‖ ^ 2 ≤
          a j * ‖(hTA.eigenvectorBasis (by simp)).repr v j‖ ^ 2 +
            dMin * (a j ^ 2 * ‖(hTA.eigenvectorBasis (by simp)).repr v j‖ ^ 2)
        nlinarith
      · have hzero : (hTA.eigenvectorBasis (by simp)).repr v j = 0 := hvA j (not_le.mp hji)
        simp [hzero]
    have hhigh : (inner ℂ v (TB v)).re ≤ b i * ‖v‖ ^ 2 := by
      rw [norm_sq_eq_sum_repr hTB v, inner_re_eq_sum_eigenvalues hTB v, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : i ≤ j
      · have hle : b j ≤ b i := hTB.eigenvalues_antitone (by simp) hij
        have hnn : 0 ≤ ‖(hTB.eigenvectorBasis (by simp)).repr v j‖ ^ 2 := sq_nonneg _
        change b j * ‖(hTB.eigenvectorBasis (by simp)).repr v j‖ ^ 2 ≤
          b i * ‖(hTB.eigenvectorBasis (by simp)).repr v j‖ ^ 2
        nlinarith
      · have hzero : (hTB.eigenvectorBasis (by simp)).repr v j = 0 := hvB j (not_le.mp hij)
        simp [hzero]
    have hmid := (hquad_bounds v).1
    nlinarith
  · obtain ⟨v, hv_ne, hvB, hvA⟩ := exists_nonzero_inter
      (hTB.eigenvectorBasis (by simp)) (hTA.eigenvectorBasis (by simp)) i
    have hv_norm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    have hlow : b i * ‖v‖ ^ 2 ≤ (inner ℂ v (TB v)).re := by
      rw [norm_sq_eq_sum_repr hTB v, inner_re_eq_sum_eigenvalues hTB v, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      by_cases hji : j ≤ i
      · have hle : b i ≤ b j := hTB.eigenvalues_antitone (by simp) hji
        have hnn : 0 ≤ ‖(hTB.eigenvectorBasis (by simp)).repr v j‖ ^ 2 := sq_nonneg _
        change b i * ‖(hTB.eigenvectorBasis (by simp)).repr v j‖ ^ 2 ≤
          b j * ‖(hTB.eigenvectorBasis (by simp)).repr v j‖ ^ 2
        nlinarith
      · have hzero : (hTB.eigenvectorBasis (by simp)).repr v j = 0 := hvB j (not_le.mp hji)
        simp [hzero]
    have hhigh : (inner ℂ v (TA v)).re + dMax * ‖TA v‖ ^ 2 ≤ (a i + dMax * a i ^ 2) * ‖v‖ ^ 2 := by
      rw [norm_sq_eq_sum_repr hTA v, inner_re_eq_sum_eigenvalues hTA v,
        norm_sq_apply_eq_sum_eigenvalues hTA v, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : i ≤ j
      · have hle : a j ≤ a i := hTA.eigenvalues_antitone (by simp) hij
        have haj : 0 < a j := ha_pos j
        have hsq : a j ^ 2 ≤ a i ^ 2 := by nlinarith
        have hcoeff : a j + dMax * a j ^ 2 ≤ a i + dMax * a i ^ 2 := by nlinarith
        have hnn : 0 ≤ ‖(hTA.eigenvectorBasis (by simp)).repr v j‖ ^ 2 := sq_nonneg _
        change a j * ‖(hTA.eigenvectorBasis (by simp)).repr v j‖ ^ 2 +
            dMax * (a j ^ 2 * ‖(hTA.eigenvectorBasis (by simp)).repr v j‖ ^ 2) ≤
          (a i + dMax * a i ^ 2) * ‖(hTA.eigenvectorBasis (by simp)).repr v j‖ ^ 2
        nlinarith
      · have hzero : (hTA.eigenvectorBasis (by simp)).repr v j = 0 := hvA j (not_le.mp hij)
        simp [hzero]
    have hmid := (hquad_bounds v).2
    nlinarith
