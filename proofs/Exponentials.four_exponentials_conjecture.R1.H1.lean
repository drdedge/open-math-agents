import OMAReductions.R_Exponentials_four_exponentials_conjecture_R1
import Mathlib

/-! Proof of Exponentials.four_exponentials_conjecture.R1.H1.
Normalizes linearly independent pairs `(x, y)` via `w = x 0 * y 0`, `α = x 1 / x 0`, `β = y 1 / y 0`. -/

open Complex

theorem OMA.solution :
    OMA.R_Exponentials_four_exponentials_conjecture_R1.H1 := by
  intro h x y hx hy
  have hx0 : x 0 ≠ 0 := hx.ne_zero 0
  have hy0 : y 0 ≠ 0 := hy.ne_zero 0
  have hw : x 0 * y 0 ≠ 0 := mul_ne_zero hx0 hy0
  have hα : ∀ q : ℚ, x 1 / x 0 ≠ (q : ℂ) := by
    intro q hq
    have hx1 : x 1 = (q : ℂ) * x 0 := (div_eq_iff hx0).mp hq
    have hcomb : (-q) • x 0 + (1 : ℚ) • x 1 = 0 := by
      simp [Rat.smul_def, hx1]
    have hlin := (Fintype.linearIndependent_iff.mp hx) ![(-q), 1] (by
      simpa [Fin.sum_univ_two] using hcomb) 1
    norm_num at hlin
  have hβ : ∀ q : ℚ, y 1 / y 0 ≠ (q : ℂ) := by
    intro q hq
    have hy1 : y 1 = (q : ℂ) * y 0 := (div_eq_iff hy0).mp hq
    have hcomb : (-q) • y 0 + (1 : ℚ) • y 1 = 0 := by
      simp [Rat.smul_def, hy1]
    have hlin := (Fintype.linearIndependent_iff.mp hy) ![(-q), 1] (by
      simpa [Fin.sum_univ_two] using hcomb) 1
    norm_num at hlin
  rcases h (x 0 * y 0) (x 1 / x 0) (y 1 / y 0) hw hα hβ with h00 | h10 | h01 | h11
  · exact ⟨0, 0, h00⟩
  · refine ⟨1, 0, ?_⟩
    rwa [show (x 1 / x 0) * (x 0 * y 0) = x 1 * y 0 by field_simp] at h10
  · refine ⟨0, 1, ?_⟩
    rwa [show (y 1 / y 0) * (x 0 * y 0) = x 0 * y 1 by field_simp] at h01
  · refine ⟨1, 1, ?_⟩
    rwa [show (x 1 / x 0) * (y 1 / y 0) * (x 0 * y 0) = x 1 * y 1 by field_simp] at h11
