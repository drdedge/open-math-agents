import OMAReductions.R_RiemannZetaValues_irrational_seven_R1
import Mathlib

/-! Proof of RiemannZetaValues.irrational_seven.R1.H1.
Evaluates `riemannZeta 7` as `∑' n : ℕ, 1 / (n : ℝ) ^ 7`, splits even and odd terms to relate it
to `λ(7) = (127 / 128) * ζ(7)`, and deduces irrationality from the Apéry linear-form criterion. -/

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_seven_R1.H1 := by
  intro h
  let f : ℕ → ℝ := fun n => (1 : ℝ) / (n : ℝ) ^ 7
  set S : ℝ := ∑' n : ℕ, f n
  set L : ℝ := ∑' n : ℕ, f (2 * n + 1)
  have hsum : Summable f := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have heven : Summable (fun k : ℕ => f (2 * k)) :=
    hsum.comp_injective (fun _ _ h => by omega)
  have hodd : Summable (fun k : ℕ => f (2 * k + 1)) :=
    hsum.comp_injective (fun _ _ h => by omega)
  have hsplit : (∑' k : ℕ, f (2 * k)) + L = S := tsum_even_add_odd heven hodd
  have heven_eq : (∑' k : ℕ, f (2 * k)) = (1 / 128 : ℝ) * S := by
    rw [← tsum_mul_left]
    congr 1
    ext k
    dsimp only [f]
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow]
    norm_num
    ring
  have hSL : S = (128 / 127 : ℝ) * L := by linarith
  have hIrrL : Irrational L := by
    rintro ⟨r, hr⟩
    have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
    obtain ⟨p, q, hpos, hlt⟩ := h (r.den : ℝ)⁻¹ (inv_pos.mpr hden_pos)
    have hL_eq : L = (r : ℝ) := hr.symm
    change 0 < |(q : ℝ) * L - (p : ℝ)| at hpos
    change |(q : ℝ) * L - (p : ℝ)| < (r.den : ℝ)⁻¹ at hlt
    rw [hL_eq] at hpos hlt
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
          < (r.den : ℝ) * (r.den : ℝ)⁻¹ := mul_lt_mul_of_pos_left hlt hden_pos
        _ = 1 := mul_inv_cancel₀ hden_pos.ne'
    have hne : ((q : ℤ) * r.num - p * (r.den : ℤ)) ≠ 0 := by
      intro hz
      rw [hz, Int.cast_zero, abs_zero] at h1
      exact lt_irrefl 0 h1
    have hge1 : (1 : ℝ) ≤ |(((q : ℤ) * r.num - p * (r.den : ℤ) : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hne
    linarith
  have hIrrS : Irrational S := by
    rintro ⟨r, hr⟩
    apply hIrrL
    refine ⟨(127 / 128 : ℚ) * r, ?_⟩
    push_cast
    linarith
  have hzeta : riemannZeta 7 = (S : ℂ) := by
    have hre : 1 < (7 : ℂ).re := by simp
    rw [zeta_eq_tsum_one_div_nat_cpow hre]
    rw [show (S : ℂ) = ∑' n : ℕ, (f n : ℂ) from Complex.ofReal_tsum f]
    congr 1
    ext n
    dsimp only [f]
    rw [show (7 : ℂ) = ((7 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    push_cast
    rfl
  exact ⟨S, hIrrS, hzeta⟩
