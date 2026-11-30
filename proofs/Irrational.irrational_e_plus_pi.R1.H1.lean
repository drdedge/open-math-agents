import OMAReductions.R_Irrational_irrational_e_plus_pi_R1
import Mathlib

/-! Proof of Irrational.irrational_e_plus_pi.R1.H1.
If `e + π = a / b` were rational, multiplying `0 < |q * (a / b) - p| < 1 / (b + 1)` by `b`
would produce an integer strictly between `0` and `1`. -/

theorem OMA.solution : OMA.R_Irrational_irrational_e_plus_pi_R1.H1 := by
  intro h
  rintro ⟨r, hr⟩
  obtain ⟨p, q, hpos, hlt⟩ := h r.den
  rw [← hr] at hpos hlt
  have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
  have heq : (r.den : ℝ) * ((q : ℝ) * (r : ℝ) - (p : ℝ)) =
      (((q : ℤ) * r.num - p * (r.den : ℤ) : ℤ) : ℝ) := by
    rw [Rat.cast_def]
    push_cast
    field_simp [hden_pos.ne']
  have habs : (r.den : ℝ) * |(q : ℝ) * (r : ℝ) - (p : ℝ)| =
      |(((q : ℤ) * r.num - p * (r.den : ℤ) : ℤ) : ℝ)| := by
    rw [← abs_of_pos hden_pos, ← abs_mul, heq]
  have h1 : (0 : ℝ) < |(((q : ℤ) * r.num - p * (r.den : ℤ) : ℤ) : ℝ)| := by
    rw [← habs]; exact mul_pos hden_pos hpos
  have h2 : |(((q : ℤ) * r.num - p * (r.den : ℤ) : ℤ) : ℝ)| < 1 := by
    rw [← habs]
    calc (r.den : ℝ) * |(q : ℝ) * (r : ℝ) - (p : ℝ)|
        < (r.den : ℝ) * ((r.den : ℝ) + 1)⁻¹ := mul_lt_mul_of_pos_left hlt hden_pos
      _ = (r.den : ℝ) / ((r.den : ℝ) + 1) := by rw [div_eq_mul_inv]
      _ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hne : ((q : ℤ) * r.num - p * (r.den : ℤ)) ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero, abs_zero] at h1
    exact lt_irrefl 0 h1
  have hge1 : (1 : ℝ) ≤ |(((q : ℤ) * r.num - p * (r.den : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne
  linarith
