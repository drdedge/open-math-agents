import OMAStatements.S_mse_1737737

open OMA.S_mse_1737737

private lemma pairs_length : ∀ m a : ℕ, (pairs a m).length = (m + 1) / 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a
    match m with
    | 0 => simp [pairs]
    | 1 => simp [pairs]
    | n + 2 =>
      unfold pairs
      simp only [List.length_cons]
      rw [ih n (by omega) (a + 1)]
      omega

private lemma eval_pairs {K : Type} [Field K] (b : ℕ → K) :
    ∀ m a : ℕ, eval b (pairs a m) =
      ∑ j ∈ Finset.range m, ((weight (a + m - 1 - j) : ℕ) : K) * (b (a + j) * b (a + m - 1 - j)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a
    match m with
    | 0 => simp [pairs, eval]
    | 1 =>
      simp only [pairs, eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Finset.sum_range_one]
      simp
    | n + 2 =>
      unfold pairs eval
      simp only [List.map_cons, List.sum_cons]
      change ((weight a + weight (a + n + 1) : ℕ) : K) * (b a * b (a + n + 1)) +
          eval b (pairs (a + 1) n) = _
      rw [ih n (by omega) (a + 1)]
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hlast : a + (n + 2) - 1 - (n + 1) = a := by omega
      have hfirst : a + (n + 2) - 1 - 0 = a + n + 1 := by omega
      have hmid : ∑ k ∈ Finset.range n,
          ((weight (a + (n + 2) - 1 - (k + 1)) : ℕ) : K) * (b (a + (k + 1)) * b (a + (n + 2) - 1 - (k + 1))) =
          ∑ j ∈ Finset.range n,
          ((weight (a + 1 + n - 1 - j) : ℕ) : K) * (b (a + 1 + j) * b (a + 1 + n - 1 - j)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have h1 : a + (n + 2) - 1 - (j + 1) = a + 1 + n - 1 - j := by omega
        have h2 : a + (j + 1) = a + 1 + j := by omega
        rw [h1, h2]
      rw [hmid, hlast, hfirst]
      have ha1 : a + (n + 1) = a + n + 1 := by omega
      rw [ha1, add_zero, Nat.cast_add]
      ring

theorem OMA.solution : type_of% @OMA.S_mse_1737737.main := by
  intro K _ _ P _ b hrec n hn
  refine ⟨?_, ?_, ?_⟩
  · rw [hrec n hn]
    congr 1
    rw [eval_pairs b (n + 1) 1, Finset.sum_range_succ]
    have hlast : 1 + (n + 1) - 1 - n = 1 := by omega
    rw [hlast]
    have hw1 : weight 1 = 0 := rfl
    rw [hw1, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt := Finset.mem_range.mp hj
    have h1 : 1 + (n + 1) - 1 - j = n - j + 1 := by omega
    have h2 : 1 + j = j + 1 := by omega
    have hw : weight (n - j + 1) = (n - j + 1) * (n - j) := by
      unfold weight; simp
    rw [h1, h2, hw]
  · rw [pairs_length]; omega
  · intro hn3; rw [pairs_length]; omega
