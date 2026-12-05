import OMAStatements.S_mo_459632
import Mathlib

open MvPolynomial

namespace Aux459632

lemma affine_form (f : MvPolynomial (Fin 3) ℚ) (hd : f.totalDegree ≤ 1) :
    ∃ c0 c1 c2 c3 : ℚ, f = C c0 + C c1 * X 0 + C c2 * X 1 + C c3 * X 2 := by
  refine ⟨coeff 0 f, coeff (Finsupp.single 0 1) f, coeff (Finsupp.single 1 1) f,
    coeff (Finsupp.single 2 1) f, ?_⟩
  have e01 : (Finsupp.single 0 1 : Fin 3 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro h; have := DFunLike.congr_fun h 0; simp at this
  have e02 : (Finsupp.single 0 1 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := by
    intro h; have := DFunLike.congr_fun h 0; simp at this
  have e12 : (Finsupp.single 1 1 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := by
    intro h; have := DFunLike.congr_fun h 1; simp at this
  have z0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro h; have := DFunLike.congr_fun h 0; simp at this
  have z1 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro h; have := DFunLike.congr_fun h 1; simp at this
  have z2 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := by
    intro h; have := DFunLike.congr_fun h 2; simp at this
  ext d
  by_cases h4 : d = 0 ∨ d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 ∨ d = Finsupp.single 2 1
  · rcases h4 with rfl | rfl | rfl | rfl <;>
      simp [coeff_C, coeff_C_mul, coeff_X', e01, e02, e12, z0, z1, z2, e01.symm, e02.symm, e12.symm, z0.symm, z1.symm, z2.symm]
  · have hns : d ∉ f.support := by
      intro h
      have h1 := (le_totalDegree h).trans hd
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h1
      apply h4
      have h0 : d 0 = 0 ∨ d 0 = 1 := by omega
      have h1' : d 1 = 0 ∨ d 1 = 1 := by omega
      have h2 : d 2 = 0 ∨ d 2 = 1 := by omega
      rcases h0 with h0 | h0 <;> rcases h1' with h1' | h1' <;> rcases h2 with h2 | h2
      · left; ext i; fin_cases i <;> simp [*]
      · right; right; right; ext i; fin_cases i <;> simp [*]
      · right; right; left; ext i; fin_cases i <;> simp [*]
      · omega
      · right; left; ext i; fin_cases i <;> simp [*]
      · omega
      · omega
      · omega
    push_neg at h4
    obtain ⟨a0, a1, a2, a3⟩ := h4
    rw [notMem_support_iff.mp hns]
    simp [coeff_C, coeff_C_mul, coeff_X', Ne.symm a0, Ne.symm a1, Ne.symm a2, Ne.symm a3]

open OMA.S_mo_459632 in
lemma key (f g : MvPolynomial (Fin 3) ℚ) (hfs : f.IsSymmetric) (hd : f.totalDegree = 1)
    (hfg : f * g = s3 - s21 + s111) : False := by
  obtain ⟨c0, c1, c2, c3, hf⟩ := affine_form f hd.le
  have hE : ∀ p : Fin 3 → ℚ, eval p f = c0 + c1 * p 0 + c2 * p 1 + c3 * p 2 := by
    intro p; rw [hf]; simp
  have hP : ∀ p : Fin 3 → ℚ, eval p f * eval p g = p 0 ^ 3 + p 1 ^ 3 + p 2 ^ 3 := by
    intro p
    rw [← map_mul, hfg]
    simp [s3, s21, s111]
    ring
  have hsym : ∀ (e : Equiv.Perm (Fin 3)) (p : Fin 3 → ℚ), eval (p ∘ e) f = eval p f := by
    intro e p
    rw [← eval_rename, hfs e]
  have h1 := hsym (Equiv.swap 0 1) ![1, 0, 0]
  have h2 := hsym (Equiv.swap 0 2) ![1, 0, 0]
  rw [hE, hE] at h1 h2
  have s1 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have s2 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  simp [s1, s2] at h1 h2
  subst h1
  subst h2
  by_cases hc : c3 = 0
  · subst hc
    rw [hf] at hd
    simp at hd
  · have q1 : (c0 + c3 * (-c0 / c3) + c3 * 0 + c3 * 0) * eval ![-c0 / c3, 0, 0] g
        = (-c0 / c3) ^ 3 + 0 ^ 3 + 0 ^ 3 := by
      have := hP ![-c0 / c3, 0, 0]
      rw [hE] at this
      exact this
    have z : c0 + c3 * (-c0 / c3) = 0 := by field_simp; ring1
    have h3 : (-c0 / c3) ^ 3 = 0 := by
      linear_combination (eval ![-c0 / c3, 0, 0] g) * z - q1
    have h4 : -c0 / c3 = 0 := by simpa using h3
    have hc0 : c0 = 0 := by
      rcases div_eq_zero_iff.mp h4 with h | h
      · linarith
      · exact absurd h hc
    have q2 : (c0 + c3 * 1 + c3 * 1 + c3 * (-2)) * eval ![1, 1, -2] g
        = (1 : ℚ) ^ 3 + 1 ^ 3 + (-2) ^ 3 := by
      have := hP ![1, 1, -2]
      rw [hE] at this
      exact this
    have : (0 : ℚ) = -6 := by
      linear_combination q2 - (eval ![1, 1, -2] g) * hc0
    norm_num at this

end Aux459632

open OMA.S_mo_459632 in
theorem OMA.solution : type_of% @OMA.S_mo_459632.main := by
  intro f g hf hg hfg
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hne : f * g ≠ 0 := by
    intro h0
    have : eval ![1, 0, 0] (f * g) = 1 := by
      rw [hfg]; simp [s3, s21, s111]
    rw [h0] at this
    simp at this
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hne
  have hg0 : g ≠ 0 := right_ne_zero_of_mul hne
  have hdeg : (f * g).totalDegree = f.totalDegree + g.totalDegree :=
    totalDegree_mul_of_isDomain hf0 hg0
  have hle : (f * g).totalDegree ≤ 3 := by
    rw [hfg]
    have a0 : (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ).totalDegree ≤ 3 := by
      refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_) <;>
        simp [totalDegree_X_pow]
    have e : s3 - s21 + s111 = (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ) := by
      simp only [s3, s21, s111]; ring
    rw [e]; exact a0
  have : f.totalDegree = 1 ∨ g.totalDegree = 1 := by omega
  rcases this with h | h
  · exact Aux459632.key f g hf h hfg
  · exact Aux459632.key g f hg h (by rw [mul_comm]; exact hfg)
