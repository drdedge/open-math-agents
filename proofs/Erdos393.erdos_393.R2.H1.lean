import OMAReductions.R_Erdos393_erdos_393_R2

open Filter
open scoped Nat

theorem OMA.solution : OMA.R_Erdos393_erdos_393_R2.H1 := by
  intro h
  rw [Filter.tendsto_atTop_atTop]
  intro M
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h M)
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hprod : ∏ i ∈ Finset.Ico 1 (n + 1), i = n ! := Finset.prod_Ico_id_eq_factorial n
  have hne : {m : ℕ | 1 ≤ m ∧ ∃ a : ℕ, ∃ s ⊆ Finset.Icc a (a + m), a ∈ s ∧ a + m ∈ s ∧
      ∏ i ∈ s, i = n !}.Nonempty := by
    refine ⟨n - 1, by omega, 1, Finset.Ico 1 (n + 1), ?_, ?_, ?_, hprod⟩
    · intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
      exact Finset.mem_Icc.2 ⟨h1, by omega⟩
    · exact Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
    · exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
  have hmem := Nat.sInf_mem hne
  obtain ⟨hm1, a, s, hs_sub, ha, hb, hsp⟩ := hmem
  by_contra hlt
  push_neg at hlt
  exact hN n hnN (Erdos393.f n) hm1 (le_of_lt hlt) a s hs_sub ha hb hsp
