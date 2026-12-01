import OMAStatements.S_mo_265674

open OMA.S_mo_265674

theorem OMA.solution : type_of% @OMA.S_mo_265674.main := by
  intro n m p q A B b C D γ
  let A' : Matrix (Fin (p + q + q)) (Fin n) ℝ := fun i j =>
    if h1 : i.val < p then A ⟨i.val, h1⟩ j
    else if h2 : i.val < p + q then C ⟨i.val - p, by omega⟩ j
    else -C ⟨i.val - (p + q), by omega⟩ j
  let B' : Matrix (Fin (p + q + q)) (Fin m) ℝ := fun i j =>
    if h1 : i.val < p then B ⟨i.val, h1⟩ j
    else if h2 : i.val < p + q then D ⟨i.val - p, by omega⟩ j
    else -D ⟨i.val - (p + q), by omega⟩ j
  let b' : Fin (p + q + q) → ℝ := fun i =>
    if h1 : i.val < p then b ⟨i.val, h1⟩
    else if h2 : i.val < p + q then γ ⟨i.val - p, by omega⟩
    else -γ ⟨i.val - (p + q), by omega⟩
  refine ⟨A', B', b', ?_⟩
  ext ⟨x, y⟩
  simp only [feas, Set.mem_setOf_eq]
  let yr : Fin m → ℝ := fun j => (y j : ℝ)
  constructor
  · rintro ⟨hAB, hCD⟩ i
    change (A'.mulVec x + B'.mulVec yr) i ≤ b' i
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, A', B', b']
    by_cases h1 : i.val < p
    · simp only [dif_pos h1]
      exact hAB ⟨i.val, h1⟩
    · by_cases h2 : i.val < p + q
      · simp only [dif_neg h1, dif_pos h2]
        have h := congrFun hCD ⟨i.val - p, by omega⟩
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at h
        linarith
      · simp only [dif_neg h1, dif_neg h2]
        have h := congrFun hCD ⟨i.val - (p + q), by omega⟩
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at h
        have hneg :
            (∑ j : Fin n, -C ⟨i.val - (p + q), by omega⟩ j * x j) +
            (∑ j : Fin m, -D ⟨i.val - (p + q), by omega⟩ j * yr j) =
            -((∑ j : Fin n, C ⟨i.val - (p + q), by omega⟩ j * x j) +
              (∑ j : Fin m, D ⟨i.val - (p + q), by omega⟩ j * yr j)) := by
          simp only [neg_mul, Finset.sum_neg_distrib]
          ring
        rw [hneg, h]
  · intro hle
    constructor
    · intro i
      have h := hle ⟨i.val, by omega⟩
      change (A'.mulVec x + B'.mulVec yr) ⟨i.val, by omega⟩ ≤ b' ⟨i.val, by omega⟩ at h
      simpa only [Pi.add_apply, Matrix.mulVec, dotProduct, A', B', b', dif_pos i.isLt] using h
    · ext i
      have hpos := hle ⟨p + i.val, by omega⟩
      have hneg := hle ⟨p + q + i.val, by omega⟩
      change (A'.mulVec x + B'.mulVec yr) ⟨p + i.val, by omega⟩ ≤ b' ⟨p + i.val, by omega⟩ at hpos
      change (A'.mulVec x + B'.mulVec yr) ⟨p + q + i.val, by omega⟩ ≤ b' ⟨p + q + i.val, by omega⟩ at hneg
      have h1 : ¬ (p + i.val < p) := by omega
      have h2 : p + i.val < p + q := by omega
      have h3 : ¬ (p + q + i.val < p) := by omega
      have h4 : ¬ (p + q + i.val < p + q) := by omega
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, A', B', b',
        dif_neg h1, dif_pos h2, Nat.add_sub_cancel_left] at hpos
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, A', B', b',
        dif_neg h3, dif_neg h4, Nat.add_sub_cancel_left] at hneg
      have hneg' :
          (∑ j : Fin n, -C i j * x j) + (∑ j : Fin m, -D i j * yr j) =
          -((∑ j : Fin n, C i j * x j) + (∑ j : Fin m, D i j * yr j)) := by
        simp only [neg_mul, Finset.sum_neg_distrib]
        ring
      rw [hneg'] at hneg
      change (∑ j : Fin n, C i j * x j) + (∑ j : Fin m, D i j * yr j) = γ i
      linarith
