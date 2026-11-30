import OMAReductions.R_opg_p_vs_np_R1
import Mathlib

/-! Proof of opg-p-vs-np.R1.H1.
A fixed-length verifier `w.length = x.length ^ d + d` satisfies the polynomial bound
`w.length ≤ (X ^ d + C d).eval x.length`, placing `L` in `NPClass`. -/

open OMA.S_opg_p_vs_np

theorem OMA.solution : OMA.R_opg_p_vs_np_R1.H1 := by
  rintro ⟨d, R, L, hR, hlen, hiff, hnotP⟩ heq
  have hNP : L ∈ NPClass := by
    refine ⟨Polynomial.X ^ d + Polynomial.C d, R, hR, fun x => ?_⟩
    rw [hiff x]
    constructor
    · rintro ⟨w, hwl, hRw⟩
      refine ⟨w, ?_, hRw⟩
      simp [hwl]
    · rintro ⟨w, _, hRw⟩
      exact ⟨w, hlen x w hRw, hRw⟩
  rw [← heq] at hNP
  exact hnotP hNP
