import OMAReductions.R_Erdos5_erdos_5_R2

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_Erdos5_erdos_5_R2.H1 := by
  intro h C hC
  have step : ∀ M N : ℕ, ∃ n ≥ N, |Erdos5.normalizedGap n - C| < 1 / ((M : ℝ) + 1) := h C hC
  let seq : ℕ → ℕ := Nat.rec
    (Classical.choose (step 0 0))
    (fun i prev => Classical.choose (step (i + 1) (prev + 1)))
  have hstrict : StrictMono seq := by
    refine strictMono_nat_of_lt_succ fun i => ?_
    have hge : seq (i + 1) ≥ seq i + 1 := (Classical.choose_spec (step (i + 1) (seq i + 1))).1
    omega
  have happrox : ∀ i : ℕ, |Erdos5.normalizedGap (seq i) - C| < 1 / ((i : ℝ) + 1) := by
    intro i
    cases i with
    | zero => simpa [seq] using (Classical.choose_spec (step 0 0)).2
    | succ k => simpa [seq, Nat.cast_add, Nat.cast_one] using (Classical.choose_spec (step (k + 1) (seq k + 1))).2
  refine ⟨seq, hstrict, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨k, fun i hi => ?_⟩
  rw [Real.dist_eq]
  have h1 := happrox i
  have hle : (1 : ℝ) / ((i : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hi 1
  exact lt_trans (lt_of_lt_of_le h1 hle) (by simpa [Nat.cast_add, Nat.cast_one] using hk)
