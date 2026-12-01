import OMAReductions.R_Erdos420_erdos_420_parts_iii_R2

open Filter
open scoped ArithmeticFunction.sigma

private lemma dense_Ioi_one_of_rat_approx (f : ℕ → ℝ)
    (h : ∀ a b k : ℕ, 0 < b → b < a → ∃ n : ℕ,
      ((k : ℤ) + 1) * |((σ 0 (n + ⌊f n⌋₊).factorial : ℕ) : ℤ) * b - a * ((σ 0 n.factorial : ℕ) : ℤ)| <
        b * ((σ 0 n.factorial : ℕ) : ℤ)) :
    Set.Ioi (1 : ℝ) ⊆ closure (Set.range (Erdos420.F f)) := by
  intro x hx
  rw [Set.mem_Ioi] at hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  let lo : ℝ := max 1 (x - ε / 2)
  have hlo_lt : lo < x := max_lt hx (by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo_lt
  have hq_gt1 : (1 : ℚ) < q := by
    have : (1 : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq1
    exact_mod_cast this
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr (lt_trans zero_lt_one hq_gt1)
  set a : ℕ := q.num.toNat
  set b : ℕ := q.den
  have hb_pos : 0 < b := q.den_pos
  have ha_eq : (a : ℤ) = q.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
  have hq_eq : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [Rat.cast_def]
    have : (q.num : ℝ) = (a : ℝ) := by exact_mod_cast ha_eq.symm
    rw [this]
  have hb_lt_a : b < a := by
    have h1 : (1 : ℝ) < (a : ℝ) / (b : ℝ) := by rw [← hq_eq]; exact_mod_cast hq_gt1
    have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
    rw [one_lt_div hbR] at h1
    exact_mod_cast h1
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨n, hn⟩ := h a b k hb_pos hb_lt_a
  refine ⟨Erdos420.F f n, ⟨n, rfl⟩, ?_⟩
  rw [Real.dist_eq]
  have htau_pos : (0 : ℝ) < (σ 0 n.factorial : ℝ) := by
    exact_mod_cast ArithmeticFunction.sigma_pos 0 _ (Nat.factorial_ne_zero n)
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
  have hnR :
      ((k : ℝ) + 1) * |(σ 0 (n + ⌊f n⌋₊).factorial : ℝ) * (b : ℝ) - (a : ℝ) * (σ 0 n.factorial : ℝ)| <
        (b : ℝ) * (σ 0 n.factorial : ℝ) := by
    have h1 :
        ((((k : ℤ) + 1) * |((σ 0 (n + ⌊f n⌋₊).factorial : ℕ) : ℤ) * b - a * ((σ 0 n.factorial : ℕ) : ℤ)| : ℤ) : ℝ) <
          ((b * ((σ 0 n.factorial : ℕ) : ℤ) : ℤ) : ℝ) := by exact_mod_cast hn
    simpa [Int.cast_abs] using h1
  have hF_sub :
      Erdos420.F f n - (q : ℝ) =
        ((σ 0 (n + ⌊f n⌋₊).factorial : ℝ) * (b : ℝ) - (a : ℝ) * (σ 0 n.factorial : ℝ)) /
          ((b : ℝ) * (σ 0 n.factorial : ℝ)) := by
    rw [Erdos420.F, hq_eq]
    field_simp
  have hdist1 : |Erdos420.F f n - (q : ℝ)| < ε / 2 := by
    rw [hF_sub, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (b : ℝ) * (σ 0 n.factorial : ℝ)),
      div_lt_iff₀ (by positivity)]
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlt1 :
        |(σ 0 (n + ⌊f n⌋₊).factorial : ℝ) * (b : ℝ) - (a : ℝ) * (σ 0 n.factorial : ℝ)| <
          ((b : ℝ) * (σ 0 n.factorial : ℝ)) / ((k : ℝ) + 1) := by
      rw [lt_div_iff₀ hkpos]; linarith
    have hlt2 :
        ((b : ℝ) * (σ 0 n.factorial : ℝ)) / ((k : ℝ) + 1) < (ε / 2) * ((b : ℝ) * (σ 0 n.factorial : ℝ)) := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_lt_mul_of_pos_right (by simpa [Nat.cast_add, Nat.cast_one] using hk) (by positivity)
    linarith
  have hdist2 : |x - (q : ℝ)| < ε / 2 := by
    have hql : x - ε / 2 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
    rw [abs_of_pos (by linarith)]
    linarith
  have htri : |x - Erdos420.F f n| ≤ |x - (q : ℝ)| + |Erdos420.F f n - (q : ℝ)| := by
    calc |x - Erdos420.F f n| = |(x - (q : ℝ)) + ((q : ℝ) - Erdos420.F f n)| := by ring_nf
      _ ≤ |x - (q : ℝ)| + |(q : ℝ) - Erdos420.F f n| := abs_add_le _ _
      _ = |x - (q : ℝ)| + |Erdos420.F f n - (q : ℝ)| := by rw [abs_sub_comm (q : ℝ) (Erdos420.F f n)]
  linarith

theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_iii_R2.H1 :=
  fun h f hf1 hf2 hf3 => dense_Ioi_one_of_rat_approx f (h f hf1 hf2 hf3)
