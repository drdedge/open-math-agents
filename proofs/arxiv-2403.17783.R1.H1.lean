import OMAReductions.R_arxiv_2403_17783_R1

theorem OMA.solution : OMA.R_arxiv_2403_17783_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨Real.sqrt (C : ℝ), fun n hn G hG S x hS => ?_⟩
  have hle := hC n hn G hG S x hS
  have hleR :
      (S.card : ℝ) ^ 2 ≤
        (C : ℝ) * (Nat.card (MulAction.stabilizer G x) : ℝ) ^ 2 * (n : ℝ) := by
    exact_mod_cast hle
  have hsq :
      (Real.sqrt (C : ℝ) * (Nat.card (MulAction.stabilizer G x) : ℝ) * Real.sqrt (n : ℝ)) ^ 2 =
        (C : ℝ) * (Nat.card (MulAction.stabilizer G x) : ℝ) ^ 2 * (n : ℝ) := by
    have h1 : Real.sqrt (C : ℝ) ^ 2 = (C : ℝ) := Real.sq_sqrt (Nat.cast_nonneg C)
    have h2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    calc
      (Real.sqrt (C : ℝ) * (Nat.card (MulAction.stabilizer G x) : ℝ) * Real.sqrt (n : ℝ)) ^ 2
          = Real.sqrt (C : ℝ) ^ 2 * (Nat.card (MulAction.stabilizer G x) : ℝ) ^ 2 * Real.sqrt (n : ℝ) ^ 2 := by ring
      _ = (C : ℝ) * (Nat.card (MulAction.stabilizer G x) : ℝ) ^ 2 * (n : ℝ) := by rw [h1, h2]
  have hnn : 0 ≤ Real.sqrt (C : ℝ) * (Nat.card (MulAction.stabilizer G x) : ℝ) * Real.sqrt (n : ℝ) := by
    positivity
  by_contra hlt
  push_neg at hlt
  have : (Real.sqrt (C : ℝ) * (Nat.card (MulAction.stabilizer G x) : ℝ) * Real.sqrt (n : ℝ)) ^ 2 < (S.card : ℝ) ^ 2 := by
    nlinarith
  linarith
