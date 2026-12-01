import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R3

theorem OMA.solution : OMA.R_BurningNumberConjecture_burning_number_conjecture_R3.H1 := by
  intro h V _ G hG
  have hle := h G hG
  have hcard : 0 < Fintype.card V := by
    haveI : Nonempty V := hG.nonempty
    exact Fintype.card_pos
  set s := Nat.sqrt (Fintype.card V - 1)
  have hs2 : s ^ 2 < Fintype.card V := by
    have h1 : s * s ≤ Fintype.card V - 1 := Nat.sqrt_le (Fintype.card V - 1)
    have h2 : s ^ 2 = s * s := sq s
    omega
  have hs_lt : (s : ℝ) < Real.sqrt (Fintype.card V : ℝ) := by
    rw [Real.lt_sqrt (Nat.cast_nonneg s)]
    exact_mod_cast hs2
  have hceil : s < ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊ := Nat.lt_ceil.mpr hs_lt
  omega
