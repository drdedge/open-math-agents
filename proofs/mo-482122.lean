import OMAStatements.S_mo_482122
import Mathlib

lemma OMA_mo482122_hz (z : ℂ) (h : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, Complex.conj_mul', h]; norm_num

lemma OMA_mo482122_unit {n : ℕ} (w : Matrix (Fin n) (Fin n) ℂ) (z : ℂ)
    (hw : w ∈ Matrix.unitaryGroup (Fin n) ℂ) (h : ‖z‖ = 1) :
    star z • w ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hw ⊢
  rw [star_smul, star_star, smul_mul_smul_comm, OMA_mo482122_hz z h, one_smul]
  exact hw

open OMA.S_mo_482122 in
theorem OMA.solution : type_of% @OMA.S_mo_482122.main := by
  intro n hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w z hw hz
    obtain ⟨hw1, hw2⟩ := hw
    exact OMA_mo482122_unit w z hw1 hz
  · intro w w' z z'
    simp only [ψ]
    rw [smul_mul_smul_comm, star_mul']
  · intro U hU
    have hU' := Matrix.mem_unitaryGroup_iff.mp hU
    have hd : Matrix.det U * star (Matrix.det U) = 1 := by
      have := congrArg Matrix.det hU'
      rwa [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
        Matrix.det_one] at this
    have hnorm : ‖Matrix.det U‖ = 1 := by
      rw [Complex.star_def, Complex.mul_conj'] at hd
      have h2 : ‖Matrix.det U‖ ^ 2 = 1 := by exact_mod_cast hd
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (Matrix.det U) (show 0 < n by omega)
    have han : ‖a‖ = 1 := by
      have h3 : ‖a‖ ^ n = 1 := by rw [← norm_pow, ha, hnorm]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp h3
    have hz := OMA_mo482122_hz a han
    have hSU : star a • U ∈ SU n := by
      refine And.intro (OMA_mo482122_unit U a hU han) ?_
      rw [Matrix.det_smul, Fintype.card_fin, ← ha, ← mul_pow, hz, one_pow]
    refine ⟨star a • U, star a, hSU, by rw [norm_star, han], ?_⟩
    simp only [ψ]
    rw [star_star, smul_smul, mul_comm, hz, one_smul]
  · intro w z hw hz
    obtain ⟨hw1, hw2⟩ := hw
    have hzz := OMA_mo482122_hz z hz
    simp only [ψ]
    constructor
    · intro h
      have hw' : w = z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        rw [← h, smul_smul, mul_comm, hzz, one_smul]
      refine ⟨?_, hw'⟩
      rw [hw', Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hw2
      exact hw2
    · rintro ⟨_, hw'⟩
      rw [hw', smul_smul, hzz, one_smul]
