import OMAReductions.R_riemannZeta_simple_prop_lt_R2

open ZetaZeros Filter Asymptotics

theorem OMA.solution : OMA.R_riemannZeta_simple_prop_lt_R2.H1 := by
  rintro ⟨a, b, hb, hgt, hstep⟩
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  let c : ℝ := (a : ℝ) / (b : ℝ)
  let o : ℝ → ℝ := fun T =>
    if N riemannZeta T (2 * T) = 0 then 0
    else max (c - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)) 0
  refine ⟨c, hgt, o, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨T₀, hT₀⟩ := hstep (m + 1) (Nat.succ_pos m)
    refine Filter.eventually_atTop.2 ⟨T₀, fun T hT => ?_⟩
    have hnorm1 : ‖(1 : ℝ → ℝ) T‖ = 1 := by simp
    rw [hnorm1, mul_one, Real.norm_eq_abs]
    dsimp only [o]
    split_ifs with hN0
    · simp [le_of_lt hε]
    · have hNpos : (0 : ℝ) < (N riemannZeta T (2 * T) : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hnonneg : 0 ≤ max (c - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)) 0 :=
        le_max_right _ _
      rw [abs_of_nonneg hnonneg]
      apply max_le _ (le_of_lt hε)
      have hineq :
          ((m + 1 : ℕ) : ℝ) * (a : ℝ) * (N riemannZeta T (2 * T) : ℝ) ≤
            ((m + 1 : ℕ) : ℝ) * (b : ℝ) * (Ns riemannZeta T (2 * T) : ℝ) +
              (b : ℝ) * (N riemannZeta T (2 * T) : ℝ) := by
        exact_mod_cast hT₀ T hT
      have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hdiv :
          c - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ) ≤
            1 / ((m + 1 : ℕ) : ℝ) := by
        dsimp only [c]
        have hden : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * (b : ℝ) * (N riemannZeta T (2 * T) : ℝ) := by positivity
        have h1 :
            ((a : ℝ) / (b : ℝ) - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)) *
              (((m + 1 : ℕ) : ℝ) * (b : ℝ) * (N riemannZeta T (2 * T) : ℝ)) =
            ((m + 1 : ℕ) : ℝ) * (a : ℝ) * (N riemannZeta T (2 * T) : ℝ) -
              ((m + 1 : ℕ) : ℝ) * (b : ℝ) * (Ns riemannZeta T (2 * T) : ℝ) := by
          field_simp
        have h2 :
            (1 / ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) * (b : ℝ) * (N riemannZeta T (2 * T) : ℝ)) =
              (b : ℝ) * (N riemannZeta T (2 * T) : ℝ) := by
          field_simp
        nlinarith
      exact le_trans hdiv (le_of_lt (by simpa [Nat.cast_add, Nat.cast_one] using hm))
  · intro T _hT
    dsimp only [o]
    split_ifs with hN0
    · simp [hN0]
    · have hNpos : (0 : ℝ) < (N riemannZeta T (2 * T) : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hmax :
          c - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ) ≤
            max (c - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)) 0 :=
        le_max_left _ _
      have hsub :
          c - max (c - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)) 0 ≤
            (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ) := by
        linarith
      calc
        (c - max (c - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)) 0) *
            (N riemannZeta T (2 * T) : ℝ)
            ≤ ((Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)) *
                (N riemannZeta T (2 * T) : ℝ) := by
              exact mul_le_mul_of_nonneg_right hsub (le_of_lt hNpos)
        _ = (Ns riemannZeta T (2 * T) : ℝ) := div_mul_cancel₀ _ (ne_of_gt hNpos)
