import OMAStatements.S_arxiv_2610_25035

open Matrix

namespace OMA_arxiv_2610_25035

lemma lagrange_identity {n : ℕ} (lam c d : Fin n → ℝ) :
    2 * ((∑ i : Fin n, lam i * c i ^ 2) * (∑ j : Fin n, lam j * d j ^ 2) -
      (∑ i : Fin n, lam i * c i * d i) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, lam i * lam j * (c i * d j - c j * d i) ^ 2 := by
  have expand : ∀ i j : Fin n,
      lam i * lam j * (c i * d j - c j * d i) ^ 2 =
        (lam i * c i ^ 2) * (lam j * d j ^ 2) + (lam j * c j ^ 2) * (lam i * d i ^ 2) -
        2 * ((lam i * c i * d i) * (lam j * c j * d j)) := fun i j => by ring
  simp_rw [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, (lam i * c i ^ 2) * (lam j * d j ^ 2) =
      (∑ i : Fin n, lam i * c i ^ 2) * (∑ j : Fin n, lam j * d j ^ 2) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, (lam j * c j ^ 2) * (lam i * d i ^ 2) =
      (∑ j : Fin n, lam j * c j ^ 2) * (∑ i : Fin n, lam i * d i ^ 2) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h3 : ∑ i : Fin n, ∑ j : Fin n, 2 * ((lam i * c i * d i) * (lam j * c j * d j)) =
      2 * (∑ i : Fin n, lam i * c i * d i) ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [h1, h2, h3]
  ring

lemma eigvec_dot {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (i j : Fin n) :
    ⇑(hA.eigenvectorBasis i) ⬝ᵥ ⇑(hA.eigenvectorBasis j) = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal j i
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  simpa [eq_comm] using h

lemma eigvec_quad {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (i j : Fin n) :
    ⇑(hA.eigenvectorBasis i) ⬝ᵥ (A *ᵥ ⇑(hA.eigenvectorBasis j)) =
      if i = j then hA.eigenvalues j else 0 := by
  rw [hA.mulVec_eigenvectorBasis j, dotProduct_smul, eigvec_dot hA i j]
  split_ifs <;> simp

lemma quad_form_eigenbasis {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (u v : Fin n → ℝ) :
    let e := hA.eigenvectorBasis
    let c := fun i => e.repr (WithLp.toLp 2 u) i
    let d := fun i => e.repr (WithLp.toLp 2 v) i
    u ⬝ᵥ (A *ᵥ v) = ∑ i : Fin n, hA.eigenvalues i * c i * d i := by
  intro e c d
  let u' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
  let v' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hv_sum : v' = ∑ i : Fin n, d i • e i := (e.sum_repr v').symm
  have hv_lp : v = ∑ i : Fin n, d i • ⇑(e i) := by
    have := congrArg WithLp.ofLp hv_sum
    simpa [v'] using this
  have hAv : A *ᵥ v = ∑ i : Fin n, (hA.eigenvalues i * d i) • ⇑(e i) := by
    rw [hv_lp, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_smul, hA.mulVec_eigenvectorBasis i, smul_smul, mul_comm (d i)]
  have hu_sum : u' = ∑ i : Fin n, c i • e i := (e.sum_repr u').symm
  have hu_lp : u = ∑ i : Fin n, c i • ⇑(e i) := by
    have := congrArg WithLp.ofLp hu_sum
    simpa [u'] using this
  rw [hu_lp, hAv, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_sum, Finset.sum_eq_single i]
  · have hd1 : ⇑(e i) ⬝ᵥ ⇑(e i) = 1 := by simpa using eigvec_dot hA i i
    simp [smul_dotProduct, dotProduct_smul]
    rw [hd1]
    ring
  · intro j _ hji
    have hd0 : ⇑(e i) ⬝ᵥ ⇑(e j) = 0 := by simpa [hji.symm] using eigvec_dot hA i j
    simp [smul_dotProduct, dotProduct_smul, hd0]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end OMA_arxiv_2610_25035

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25035.main := by
  intro n A hA
  constructor
  · intro hsad
    have hcontra : ∀ (i j : Fin n), i ≠ j →
        0 < hA.eigenvalues i * hA.eigenvalues j → False := by
      intro i j hij hmul
      let u : Fin n → ℝ := ⇑(hA.eigenvectorBasis i)
      let v : Fin n → ℝ := ⇑(hA.eigenvectorBasis j)
      have huu : u ⬝ᵥ u = 1 := by simp [u, OMA_arxiv_2610_25035.eigvec_dot hA i i]
      have hvv : v ⬝ᵥ v = 1 := by simp [v, OMA_arxiv_2610_25035.eigvec_dot hA j j]
      have huv : u ⬝ᵥ v = 0 := by simp [u, v, OMA_arxiv_2610_25035.eigvec_dot hA i j, hij]
      have hs := hsad u v huu hvv huv
      have hAu : u ⬝ᵥ (A *ᵥ u) = hA.eigenvalues i := by
        simp [u, OMA_arxiv_2610_25035.eigvec_quad hA i i]
      have hAv : v ⬝ᵥ (A *ᵥ v) = hA.eigenvalues j := by
        simp [v, OMA_arxiv_2610_25035.eigvec_quad hA j j]
      have hAuv : u ⬝ᵥ (A *ᵥ v) = 0 := by
        simp [u, v, OMA_arxiv_2610_25035.eigvec_quad hA i j, hij]
      rw [hAu, hAv, hAuv] at hs
      linarith
    constructor
    · by_contra hgt
      rw [Nat.not_le] at hgt
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact hcontra i j hij (mul_pos hi hj)
    · by_contra hgt
      rw [Nat.not_le] at hgt
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact hcontra i j hij (mul_pos_of_neg_of_neg hi hj)
  · rintro ⟨hpos, hneg⟩ u v _ _ _
    let e := hA.eigenvectorBasis
    let c := fun i => e.repr (WithLp.toLp 2 u) i
    let d := fun i => e.repr (WithLp.toLp 2 v) i
    have h1 := OMA_arxiv_2610_25035.quad_form_eigenbasis A hA u u
    have h2 := OMA_arxiv_2610_25035.quad_form_eigenbasis A hA v v
    have h3 := OMA_arxiv_2610_25035.quad_form_eigenbasis A hA u v
    dsimp only at h1 h2 h3
    simp_rw [mul_assoc, ← sq] at h1 h2
    rw [h1, h2, h3]
    have hlag := OMA_arxiv_2610_25035.lagrange_identity hA.eigenvalues c d
    have hterm : ∀ i j : Fin n,
        hA.eigenvalues i * hA.eigenvalues j * (c i * d j - c j * d i) ^ 2 ≤ 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · rcases lt_trichotomy (hA.eigenvalues i) 0 with hi_neg | hi0 | hi_pos
        · rcases lt_trichotomy (hA.eigenvalues j) 0 with hj_neg | hj0 | hj_pos
          · exfalso
            have hle := Finset.card_le_one.mp hneg i
              (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_neg⟩) j
              (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_neg⟩)
            exact hij hle
          · simp [hj0]
          · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hi_neg.le hj_pos.le) (sq_nonneg _)
        · simp [hi0]
        · rcases lt_trichotomy (hA.eigenvalues j) 0 with hj_neg | hj0 | hj_pos
          · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hi_pos.le hj_neg.le) (sq_nonneg _)
          · simp [hj0]
          · exfalso
            have hle := Finset.card_le_one.mp hpos i
              (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_pos⟩) j
              (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_pos⟩)
            exact hij hle
    have hsum : ∑ i : Fin n, ∑ j : Fin n,
        hA.eigenvalues i * hA.eigenvalues j * (c i * d j - c j * d i) ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => hterm i j
    linarith
