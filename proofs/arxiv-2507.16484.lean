import OMAStatements.S_arxiv_2507_16484
import Mathlib

open OMA.S_arxiv_2507_16484

lemma c2_ha : diagonalOffset 4 = 3 := by decide +kernel

lemma c2_hb : diagonalOffset 3 = 2 := by decide +kernel

lemma c2_dot (x y : Vec) : dot x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  unfold dot
  rw [Fin.sum_univ_four]

lemma c2_lift0 (x : Vec) : lift x 0 = x 0 := rfl
lemma c2_lift1 (x : Vec) : lift x 1 = x 1 + x 3 := rfl
lemma c2_lift2 (x : Vec) : lift x 2 = x 2 := rfl
lemma c2_lift3 (x : Vec) : lift x 3 = 0 := rfl
lemma c2_tail0 (t : ℝ) : tail t 0 = 2 := rfl
lemma c2_tail1 (t : ℝ) : tail t 1 = t := by
  show t * ((diagonalOffset 4 - diagonalOffset (diagonalOffset 4) : ℚ) : ℝ) = t
  rw [c2_ha, c2_hb]
  norm_num
lemma c2_tail2 (t : ℝ) : tail t 2 = 0 := rfl
lemma c2_tail3 (t : ℝ) : tail t 3 = 0 := rfl
lemma c2_cur0 : current 0 = 0 := rfl
lemma c2_cur1 : current 1 = 0 := rfl
lemma c2_cur2 : current 2 = 1 := rfl
lemma c2_cur3 : current 3 = 0 := rfl

lemma c2_dotcur (v : Vec) :
    dot (v - current) (v - current) = v 0 ^ 2 + v 1 ^ 2 + (v 2 - 1) ^ 2 + v 3 ^ 2 := by
  rw [c2_dot]
  simp only [Pi.sub_apply, c2_cur0, c2_cur1, c2_cur2, c2_cur3]
  ring

lemma c2_amgm (x y : ℝ) : x * y ≤ 500 * x ^ 2 + y ^ 2 / 2000 := by
  nlinarith [sq_nonneg (1000 * x - y)]

lemma c2_amgm' (x y : ℝ) : -(x * y) ≤ 500 * x ^ 2 + y ^ 2 / 2000 := by
  nlinarith [sq_nonneg (1000 * x + y)]

lemma c2_core (t l a0 a1 a2 a3 : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 16384)
    (n : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1)
    (E1 : 2 * (a1 + a2) = l * a0) (E2 : 2 * a0 + (1 + 3 * t) * a1 + t * a3 = l * a1)
    (E3 : 2 * a0 - a2 = l * a2)
    (H : (2 * a0 + t * (a1 + a3)) ^ 2 ≤ (1 / 10000) ^ 2 * (a0 ^ 2 + (a1 + a3) ^ 2 + a2 ^ 2)) :
    a0 ^ 2 + a1 ^ 2 + a2 ^ 2 ≤ 1 / 100 := by
  have hp : (a1 + a3) ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (a1 - a3), sq_nonneg a0, sq_nonneg a2]
  have hH : (2 * a0 + t * (a1 + a3)) ^ 2 ≤ 3 / 100000000 := by
    nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a2, sq_nonneg a3]
  have ht2 : t ^ 2 ≤ 1 / 268435456 := by
    nlinarith [mul_le_mul ht ht ht0.le (by norm_num : (0 : ℝ) ≤ 1 / 16384)]
  have h3 : t ^ 2 * (a1 + a3) ^ 2 ≤ (1 / 268435456) * 2 :=
    mul_le_mul ht2 hp (sq_nonneg _) (by norm_num)
  have tp : (t * (a1 + a3)) ^ 2 ≤ 1 / 100000000 := by
    rw [mul_pow]
    linarith
  have h0 : a0 ^ 2 ≤ 1 / 10000000 := by
    nlinarith [sq_nonneg (2 * a0 + t * (a1 + a3) + t * (a1 + a3))]
  have R12 : 2 * (a1 + a2) ^ 2 = 4 * a0 ^ 2 - a0 * a2 + (1 + 3 * t) * a0 * a1 + t * a0 * a3 := by
    linear_combination (a1 + a2) * E1 - a0 * E2 - a0 * E3
  have R3 : (2 + 3 * t) * (a1 * a2) = 2 * a0 * (a1 - a2) - t * a2 * a3 := by
    linear_combination a2 * E2 - a1 * E3
  have hd : (a1 - a2) ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (a1 + a2), sq_nonneg a0, sq_nonneg a3]
  have hw : a0 * (3 * a1 + a3) ≤ 6 := by
    nlinarith [sq_nonneg (a0 - (3 * a1 + a3)), sq_nonneg (a1 - 3 * a3), sq_nonneg a0,
      sq_nonneg a2]
  have h23 : a2 * a3 ≤ 1 / 2 := by
    nlinarith [sq_nonneg (a2 - a3), sq_nonneg a0, sq_nonneg a1]
  have A1 := c2_amgm a0 (a1 - a2)
  have B1 := c2_amgm' a0 (a1 - a2)
  have A2 : t * (a0 * (3 * a1 + a3)) ≤ t * 6 := mul_le_mul_of_nonneg_left hw ht0.le
  have B2 : t * (a2 * a3) ≤ t * (1 / 2) := mul_le_mul_of_nonneg_left h23 ht0.le
  have hS : (a1 + a2) ^ 2 ≤ 1 / 1000 := by
    first
      | linarith [R12, A1, A2, h0, hd, ht]
      | nlinarith [R12, A1, A2, h0, hd, ht]
  have hP : -(2 * (a1 * a2)) ≤ 3 / 1000 := by
    rcases le_or_gt 0 (a1 * a2) with hq | hq
    · linarith
    · have hneg := mul_nonneg ht0.le (neg_nonneg.mpr hq.le)
      first
        | linarith [R3, B1, B2, h0, hd, ht, hneg]
        | nlinarith [R3, B1, B2, h0, hd, ht, hneg]
  first
    | linarith [h0, hS, hP]
    | nlinarith [h0, hS, hP]

lemma c2_small (t l : ℝ) (x : Vec) (ht0 : 0 < t) (ht : t ≤ 1 / 16384)
    (he : eig t x l) (hn : dot x x = 1)
    (H : dot (tail t) (lift x) ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 * dot (lift x) (lift x)) :
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1 / 100 := by
  simp only [eig, c2_ha, c2_hb] at he
  obtain ⟨e1, e2, e3, -⟩ := he
  push_cast at e2
  simp only [c2_dot] at hn
  simp only [c2_dot, c2_lift0, c2_lift1, c2_lift2, c2_lift3, c2_tail0, c2_tail1, c2_tail2,
    c2_tail3] at H
  exact c2_core t l (x 0) (x 1) (x 2) (x 3) ht0 ht (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)

lemma c2_single (c a0 a1 a2 a3 : ℝ) (n : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1)
    (hs : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 ≤ 1 / 100)
    (hv : (c * a0) ^ 2 + (c * (a1 + a3)) ^ 2 + (c * a2 - 1) ^ 2 + (c * 0) ^ 2
      ≤ (1 / 10000 : ℝ) ^ 2) : False := by
  have h1 : (c * (a1 + a3)) ^ 2 ≤ 1 / 100000000 := by
    nlinarith [sq_nonneg (c * a0), sq_nonneg (c * a2 - 1)]
  have h2 : (c * a2 - 1) ^ 2 ≤ 1 / 100000000 := by
    nlinarith [sq_nonneg (c * a0), sq_nonneg (c * (a1 + a3))]
  have h3 : 2 / 5 ≤ (a1 + a3) ^ 2 := by
    nlinarith [sq_nonneg (a1 + a3 + a1), sq_nonneg a0, sq_nonneg a2]
  have h4 : c ^ 2 * (2 / 5) ≤ c ^ 2 * (a1 + a3) ^ 2 :=
    mul_le_mul_of_nonneg_left h3 (sq_nonneg c)
  have h5 : c ^ 2 ≤ 1 / 40000000 := by
    first
      | linarith [h4, h1]
      | nlinarith [h4, h1]
  have ha2 : a2 ^ 2 ≤ 1 / 100 := by nlinarith [sq_nonneg a0, sq_nonneg a1]
  have h6 : c ^ 2 * a2 ^ 2 ≤ c ^ 2 * (1 / 100) := mul_le_mul_of_nonneg_left ha2 (sq_nonneg c)
  have h7 := sq_nonneg (c * a2 + (c * a2 - 1))
  first
    | linarith [h6, h5, h2, h7]
    | nlinarith [h6, h5, h2, h7]

lemma c2_pair (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ)
    (na : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1) (nb : b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 = 1)
    (sa : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 ≤ 1 / 100) (sb : b0 ^ 2 + b1 ^ 2 + b2 ^ 2 ≤ 1 / 100)
    (hd : a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 = 0) : False := by
  have hA : 99 / 100 ≤ a3 ^ 2 := by linarith
  have hB : 99 / 100 ≤ b3 ^ 2 := by linarith
  have h1 : (a3 * b3) ^ 2 = (a0 * b0 + a1 * b1 + a2 * b2) ^ 2 := by
    have h : a3 * b3 = -(a0 * b0 + a1 * b1 + a2 * b2) := by linarith
    rw [h]
    ring
  have h2 : (a0 * b0 + a1 * b1 + a2 * b2) ^ 2
      ≤ (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) := by
    nlinarith [sq_nonneg (a0 * b1 - a1 * b0), sq_nonneg (a0 * b2 - a2 * b0),
      sq_nonneg (a1 * b2 - a2 * b1)]
  have h3 : (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) ≤ (1 / 100) * (1 / 100) :=
    mul_le_mul sa sb (by positivity) (by norm_num)
  have h4 : (99 / 100 : ℝ) * (99 / 100) ≤ a3 ^ 2 * b3 ^ 2 :=
    mul_le_mul hA hB (by norm_num) (by positivity)
  first
    | linarith [h1, h2, h3, h4]
    | nlinarith [h1, h2, h3, h4]

noncomputable def c2_A (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 2, 2, 0; 2, 1 + 3 * t, 0, t; 2, 0, -1, 0; 0, t, 0, 1 + 2 * t]

lemma c2_A_herm (t : ℝ) : (c2_A t).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [c2_A]

lemma c2_exists_basis (t : ℝ) :
    ∃ (s : Fin 4 → Vec) (l : Fin 4 → ℝ), (∀ i, eig t (s i) (l i)) ∧
      (∀ i j, dot (s i) (s j) = if i = j then 1 else 0) := by
  have hT : (Matrix.toEuclideanLin (c2_A t)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (c2_A_herm t)
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have key : ∀ i, ∃ c : ℝ, Matrix.toEuclideanLin (c2_A t) (hT.eigenvectorBasis hn i)
      = c • hT.eigenvectorBasis hn i := fun i => ⟨_, hT.apply_eigenvectorBasis hn i⟩
  choose l hl using key
  refine ⟨fun i => WithLp.ofLp (hT.eigenvectorBasis hn i), l, ?_, ?_⟩
  · intro i
    have h1 : (c2_A t).mulVec (WithLp.ofLp (hT.eigenvectorBasis hn i))
        = l i • WithLp.ofLp (hT.eigenvectorBasis hn i) := congrArg WithLp.ofLp (hl i)
    show eig t (WithLp.ofLp (hT.eigenvectorBasis hn i)) (l i)
    generalize WithLp.ofLp (hT.eigenvectorBasis hn i) = x at h1 ⊢
    have e0 := congrFun h1 0
    have e1 := congrFun h1 1
    have e2 := congrFun h1 2
    have e3 := congrFun h1 3
    simp [c2_A, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at e0 e1 e2 e3
    simp only [eig, c2_ha, c2_hb]
    push_cast
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · intro i j
    have h := orthonormal_iff_ite.mp (hT.eigenvectorBasis hn).orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [← h, c2_dot]
    simp [dotProduct, Fin.sum_univ_four] <;> ring

lemma c2_final (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 16384) :
    ¬ (∀ (s : Fin 4 → Vec) (l : Fin 4 → ℝ), (∀ i, eig t (s i) (l i)) →
      (∀ i j, dot (s i) (s j) = if i = j then 1 else 0) →
      ∃ I : Finset (Fin 4), within t (1 / 10000) s I) := by
  intro hall
  obtain ⟨s, l, he, ho⟩ := c2_exists_basis t
  obtain ⟨I, hI⟩ := hall s l he ho
  have hI' : (∀ v ∈ Submodule.span ℝ (lift '' (s '' (I : Set (Fin 4)))),
        dot (tail t) v ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 * dot v v) ∧
      ∃ v ∈ Submodule.span ℝ (lift '' (s '' (I : Set (Fin 4)))),
        dot (v - current) (v - current) ≤ (1 / 10000 : ℝ) ^ 2 := hI
  obtain ⟨h1, v, hvW, hv⟩ := hI'
  have hnorm : ∀ i, s i 0 ^ 2 + s i 1 ^ 2 + s i 2 ^ 2 + s i 3 ^ 2 = 1 := by
    intro i
    have h := ho i i
    rw [if_pos rfl, c2_dot] at h
    linarith
  have hsm : ∀ i ∈ I, s i 0 ^ 2 + s i 1 ^ 2 + s i 2 ^ 2 ≤ 1 / 100 := by
    intro i hi
    have hmem : lift (s i) ∈ Submodule.span ℝ (lift '' (s '' (I : Set (Fin 4)))) :=
      Submodule.subset_span
        (Set.mem_image_of_mem lift (Set.mem_image_of_mem s (Finset.mem_coe.mpr hi)))
    exact c2_small t (l i) (s i) ht0 ht (he i) ((ho i i).trans (if_pos rfl)) (h1 _ hmem)
  rw [c2_dotcur] at hv
  rcases I.eq_empty_or_nonempty with hI0 | ⟨i, hi⟩
  · subst hI0
    have hv0 : v = 0 := by simpa using hvW
    subst hv0
    norm_num at hv
  · by_cases huniq : ∀ j ∈ I, j = i
    · have hsub : lift '' (s '' (I : Set (Fin 4))) ⊆ {lift (s i)} := by
        rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        rw [huniq j (Finset.mem_coe.mp hj)]
        exact Set.mem_singleton _
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (Submodule.span_mono hsub hvW)
      simp only [Pi.smul_apply, smul_eq_mul, c2_lift0, c2_lift1, c2_lift2, c2_lift3] at hv
      exact c2_single c (s i 0) (s i 1) (s i 2) (s i 3) (hnorm i) (hsm i hi) (by linarith)
    · push_neg at huniq
      obtain ⟨j, hj, hji⟩ := huniq
      have h := ho i j
      rw [if_neg (Ne.symm hji), c2_dot] at h
      exact c2_pair _ _ _ _ _ _ _ _ (hnorm i) (hnorm j) (hsm i hi) (hsm j hj) h

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2507_16484.main) := by
  intro h
  have h' : ∃ m₀ : ℕ, ∀ m ≥ max 14 m₀,
      ∀ (s : Fin 4 → Vec) (l : Fin 4 → ℝ), (∀ i, eig (((1 : ℝ) / 2) ^ m) (s i) (l i)) →
      (∀ i j, dot (s i) (s j) = if i = j then 1 else 0) →
      ∃ I : Finset (Fin 4), within (((1 : ℝ) / 2) ^ m) (1 / 10000) s I := h
  obtain ⟨m₀, hm⟩ := h'
  refine c2_final (((1 : ℝ) / 2) ^ (max 14 m₀)) (by positivity) ?_ (hm (max 14 m₀) le_rfl)
  have h1 : ((1 : ℝ) / 2) ^ (max 14 m₀) ≤ ((1 : ℝ) / 2) ^ 14 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left 14 m₀)
  have h2 : ((1 : ℝ) / 2) ^ 14 = 1 / 16384 := by norm_num
  linarith
