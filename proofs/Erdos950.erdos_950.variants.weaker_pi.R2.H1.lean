import OMAReductions.R_Erdos950_erdos_950_variants_weaker_pi_R2

open Filter
open scoped Nat.Prime

theorem OMA.solution : OMA.R_Erdos950_erdos_950_variants_weaker_pi_R2.H1 := by
  intro h ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  have hjpos : 0 < m + 1 := Nat.succ_pos m
  have hjR : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hjpos
  refine (h (m + 1) hjpos).mono fun x hx => ?_
  obtain ⟨y, hyx, hlt⟩ := hx
  refine ⟨y, hyx, ?_⟩
  have hltR : ((m + 1 : ℕ) : ℝ) * (π x : ℝ) < ((m + 1 : ℕ) : ℝ) * (π y : ℝ) + (π (x - y) : ℝ) := by
    exact_mod_cast hlt
  have hdiv : (π x : ℝ) < (π y : ℝ) + (1 / ((m + 1 : ℕ) : ℝ)) * (π (x - y) : ℝ) := by
    have h1 : ((m + 1 : ℕ) : ℝ) * (π x : ℝ) <
        ((m + 1 : ℕ) : ℝ) * ((π y : ℝ) + (1 / ((m + 1 : ℕ) : ℝ)) * (π (x - y) : ℝ)) := by
      have : ((m + 1 : ℕ) : ℝ) * ((π y : ℝ) + (1 / ((m + 1 : ℕ) : ℝ)) * (π (x - y) : ℝ)) =
          ((m + 1 : ℕ) : ℝ) * (π y : ℝ) + (π (x - y) : ℝ) := by field_simp
      linarith
    exact lt_of_mul_lt_mul_left h1 (le_of_lt hjR)
  have hstep : (1 / ((m + 1 : ℕ) : ℝ)) * (π (x - y) : ℝ) ≤ ε * (π (x - y) : ℝ) :=
    mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Nat.cast_add, Nat.cast_one] using hm)) (Nat.cast_nonneg _)
  linarith
