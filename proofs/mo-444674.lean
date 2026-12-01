import OMAStatements.S_mo_444674

open OMA.S_mo_444674
open scoped Matrix

private def Pmat : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; -1, 2]
private noncomputable def Qmat : Matrix (Fin 2) (Fin 2) ℂ := !![2 / 3, -1 / 3; 1 / 3, 1 / 3]

private lemma PQ_eq_one : Pmat * Qmat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Pmat, Qmat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma QP_eq_one : Qmat * Pmat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Pmat, Qmat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma exp_t_smul_systemMatrix (t : ℂ) :
    NormedSpace.exp (t • systemMatrix) =
      Pmat * Matrix.diagonal ![Complex.exp (-t), Complex.exp (2 * t)] * Qmat := by
  let u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨Pmat, Qmat, PQ_eq_one, QP_eq_one⟩
  have hconj : t • systemMatrix = (u : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.diagonal ![-t, 2 * t] * (↑(u⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) := by
    change t • systemMatrix = Pmat * Matrix.diagonal ![-t, 2 * t] * Qmat
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [systemMatrix, Pmat, Qmat, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two] <;>
      ring
  rw [hconj, Matrix.exp_units_conj u (Matrix.diagonal ![-t, 2 * t])]
  change Pmat * NormedSpace.exp (Matrix.diagonal ![-t, 2 * t]) * Qmat = _
  congr 2
  rw [Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply, Complex.exp_eq_exp_ℂ]

private lemma orbit_coords (t : ℂ) (z₀ : Fin 2 → ℂ) :
    let w := NormedSpace.exp (t • systemMatrix) *ᵥ z₀
    2 * w 0 - w 1 = Complex.exp (-t) * (2 * z₀ 0 - z₀ 1) ∧
    w 0 + w 1 = Complex.exp (2 * t) * (z₀ 0 + z₀ 1) := by
  dsimp only
  rw [exp_t_smul_systemMatrix]
  constructor <;>
    (simp [Pmat, Qmat, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.vecMul_diagonal,
      Fin.sum_univ_two]; ring)

theorem OMA.solution : type_of% @OMA.S_mo_444674.main := by
  intro z₀ hz₀
  ext z
  simp only [Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨hu, hv⟩ := orbit_coords t z₀
    unfold cubic
    rw [hu, hv]
    calc (Complex.exp (-t) * (2 * z₀ 0 - z₀ 1)) ^ 2 * (Complex.exp (2 * t) * (z₀ 0 + z₀ 1))
        = (Complex.exp (-t) * Complex.exp (-t) * Complex.exp (2 * t)) *
            ((2 * z₀ 0 - z₀ 1) ^ 2 * (z₀ 0 + z₀ 1)) := by ring
      _ = Complex.exp ((-t) + (-t) + 2 * t) * ((2 * z₀ 0 - z₀ 1) ^ 2 * (z₀ 0 + z₀ 1)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
      _ = (2 * z₀ 0 - z₀ 1) ^ 2 * (z₀ 0 + z₀ 1) := by
            have : (-t) + (-t) + 2 * t = 0 := by ring
            rw [this, Complex.exp_zero, one_mul]
  · intro hcub
    have hu₀ : 2 * z₀ 0 - z₀ 1 ≠ 0 := by
      intro h0; apply hz₀; simp [cubic, h0]
    have hu : 2 * z 0 - z 1 ≠ 0 := by
      intro h0; apply hz₀; rw [← hcub]; simp [cubic, h0]
    let r : ℂ := (2 * z₀ 0 - z₀ 1) / (2 * z 0 - z 1)
    have hr : r ≠ 0 := div_ne_zero hu₀ hu
    let t : ℂ := Complex.log r
    have hexpt : Complex.exp t = r := Complex.exp_log hr
    have hexp_neg : Complex.exp (-t) = (2 * z 0 - z 1) / (2 * z₀ 0 - z₀ 1) := by
      rw [Complex.exp_neg, hexpt, inv_div]
    have hexp_two : Complex.exp (2 * t) = r ^ 2 := by
      rw [show (2 : ℂ) * t = t + t by ring, Complex.exp_add, hexpt, sq]
    refine ⟨t, ?_⟩
    obtain ⟨hw1, hw2⟩ := orbit_coords t z₀
    set w := NormedSpace.exp (t • systemMatrix) *ᵥ z₀
    have hw_u : 2 * w 0 - w 1 = 2 * z 0 - z 1 := by
      rw [hw1, hexp_neg, div_mul_cancel₀ _ hu₀]
    have hw_v : w 0 + w 1 = z 0 + z 1 := by
      rw [hw2, hexp_two]
      have hratio : r ^ 2 * (z₀ 0 + z₀ 1) = z 0 + z 1 := by
        have hc : (2 * z 0 - z 1) ^ 2 * (z 0 + z 1) = (2 * z₀ 0 - z₀ 1) ^ 2 * (z₀ 0 + z₀ 1) := hcub
        dsimp only [r]
        field_simp [hu]
        linear_combination hc.symm
      exact hratio
    ext i
    fin_cases i
    · have : (3 : ℂ) * w 0 = 3 * z 0 := by linear_combination hw_u + hw_v
      exact mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) this
    · have : (3 : ℂ) * w 1 = 3 * z 1 := by linear_combination 2 * hw_v - hw_u
      exact mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) this
