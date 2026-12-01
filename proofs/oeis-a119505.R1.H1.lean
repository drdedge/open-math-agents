import OMAReductions.R_oeis_a119505_R1

open OMA.S_oeis_a119505

private lemma D_eq (k n m : ℕ)
    (h1 : (n : ℝ) ≤ Real.pi * 10 ^ (k - 1))
    (h2 : Real.pi * 10 ^ (k - 1) < (n + 1 : ℕ))
    (hm : n % 10 = m) : D k = m := by
  unfold D
  have hfl : ⌊Real.pi * 10 ^ (k - 1)⌋₊ = n :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨h1, by exact_mod_cast h2⟩
  rw [hfl, hm]

private lemma D1 : D 1 = 3 := D_eq 1 3 3
  (by have := Real.pi_gt_d20; norm_num; linarith)
  (by have := Real.pi_lt_d20; norm_num; linarith) rfl

private lemma D2 : D 2 = 1 := D_eq 2 31 1
  (by have := Real.pi_gt_d20; norm_num; linarith)
  (by have := Real.pi_lt_d20; norm_num; linarith) rfl

private lemma D3 : D 3 = 4 := D_eq 3 314 4
  (by have := Real.pi_gt_d20; norm_num; linarith)
  (by have := Real.pi_lt_d20; norm_num; linarith) rfl

private lemma D4 : D 4 = 1 := D_eq 4 3141 1
  (by have := Real.pi_gt_d20; norm_num; linarith)
  (by have := Real.pi_lt_d20; norm_num; linarith) rfl

private lemma D5 : D 5 = 5 := D_eq 5 31415 5
  (by have := Real.pi_gt_d20; norm_num; linarith)
  (by have := Real.pi_lt_d20; norm_num; linarith) rfl

private lemma D6 : D 6 = 9 := D_eq 6 314159 9
  (by have := Real.pi_gt_d20; norm_num; linarith)
  (by have := Real.pi_lt_d20; norm_num; linarith) rfl

private lemma D7 : D 7 = 2 := D_eq 7 3141592 2
  (by have := Real.pi_gt_d20; norm_num; linarith)
  (by have := Real.pi_lt_d20; norm_num; linarith) rfl

private lemma D8 : D 8 = 6 := D_eq 8 31415926 6
  (by have := Real.pi_gt_d20; norm_num; linarith)
  (by have := Real.pi_lt_d20; norm_num; linarith) rfl

private lemma D9 : D 9 = 5 := D_eq 9 314159265 5
  (by have := Real.pi_gt_d20; norm_num; linarith)
  (by have := Real.pi_lt_d20; norm_num; linarith) rfl

private lemma D10 : D 10 = 3 := D_eq 10 3141592653 3
  (by have := Real.pi_gt_d20; norm_num; linarith)
  (by have := Real.pi_lt_d20; norm_num; linarith) rfl

private lemma D12 : D 12 = 8 := D_eq 12 314159265358 8
  (by have := Real.pi_gt_d20; norm_num; linarith)
  (by have := Real.pi_lt_d20; norm_num; linarith) rfl

private lemma D14 : D 14 = 7 := D_eq 14 31415926535897 7
  (by have := Real.pi_gt_d20; norm_num; linarith)
  (by have := Real.pi_lt_d20; norm_num; linarith) rfl

theorem OMA.solution : OMA.R_oeis_a119505_R1.H1 := by
  ext m
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, _, rfl⟩
    unfold a
    have hlt : D n < 10 := Nat.mod_lt _ (by decide)
    interval_cases h : D n
    · simp [D10]
    · simp [D1]
    · simp [D2]
    · simp [D3]
    · simp [D4]
    · simp [D5]
    · simp [D6]
    · simp [D7]
    · simp [D8]
    · simp [D9]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨7, by decide, by simp [a, D7, D2]⟩
    · exact ⟨14, by decide, by simp [a, D14, D7]⟩
    · exact ⟨2, by decide, by simp [a, D2, D1]⟩
    · exact ⟨1, by decide, by simp [a, D1, D3]⟩
    · exact ⟨5, by decide, by simp [a, D5]⟩
    · exact ⟨12, by decide, by simp [a, D12, D8]⟩
    · exact ⟨8, by decide, by simp [a, D8, D6]⟩
