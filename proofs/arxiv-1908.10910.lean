import OMAStatements.S_arxiv_1908_10910
import Mathlib.Tactic

namespace Proof_arxiv_1908_10910

open OMA.S_arxiv_1908_10910

end Proof_arxiv_1908_10910

open Proof_arxiv_1908_10910 OMA.S_arxiv_1908_10910

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_10910.main := by
  intro p q s hp hq hs1 hs2
  have hs_sq : 0 < 1 - s ^ 2 := by nlinarith
  have hrt_pos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr hs_sq
  have hrt_ne : Real.sqrt (1 - s ^ 2) ≠ 0 := hrt_pos.ne'
  have hrt_sq : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hs_sq.le
  have hd_sub : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * s)) s := by
    have h := (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_pow 2 s)
    simpa [pow_one] using h
  have hd_sqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2))
      (-(2 * s) / (2 * Real.sqrt (1 - s ^ 2))) s :=
    hd_sub.sqrt hs_sq.ne'
  have hd_Q : HasDerivAt (sprayQ p q)
      (p * (-(2 * s) / (2 * Real.sqrt (1 - s ^ 2))) + q) s := by
    have h1 := hd_sqrt.const_mul p
    have h2 : HasDerivAt (fun x : ℝ => q * x) q s := by
      simpa using (hasDerivAt_id s).const_mul q
    exact h1.fun_add h2
  have hderiv : deriv (sprayQ p q) s = -p * s / Real.sqrt (1 - s ^ 2) + q := by
    rw [hd_Q.deriv]
    field_simp
  have hnum : sprayQ p q s - s * deriv (sprayQ p q) s = p / Real.sqrt (1 - s ^ 2) := by
    rw [hderiv]
    unfold sprayQ
    field_simp
    ring_nf
    rw [hrt_sq]
    ring
  have hden : 1 + s * sprayQ p q s + (1 - s ^ 2) * deriv (sprayQ p q) s = 1 + q := by
    rw [hderiv]
    unfold sprayQ
    field_simp
    ring_nf
    rw [hrt_sq]
    ring
  constructor
  · unfold sprayTheta
    rw [hnum, hden]
    field_simp
  · rw [hnum, hderiv]
    field_simp
