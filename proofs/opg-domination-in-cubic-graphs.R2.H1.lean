import OMAReductions.R_opg_domination_in_cubic_graphs_R2

open OMA.S_opg_domination_in_cubic_graphs

theorem OMA.solution : OMA.R_opg_domination_in_cubic_graphs_R2.H1 := by
  intro V _ _ G _ hreg hk hcard
  have h4 : Fintype.card V = 4 := by
    have := hk.1
    omega
  have hpos : 0 < Fintype.card V := by omega
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
  refine ⟨{v}, ?_, ?_⟩
  · have hnotmem : v ∉ G.neighborFinset v := by
      simp [SimpleGraph.mem_neighborFinset]
    have hcard_ins : (insert v (G.neighborFinset v)).card = Fintype.card V := by
      rw [Finset.card_insert_of_notMem hnotmem, SimpleGraph.card_neighborFinset_eq_degree, hreg v, h4]
    have huniv : insert v (G.neighborFinset v) = Finset.univ :=
      Finset.eq_univ_of_card _ hcard_ins
    intro w
    have hw : w ∈ insert v (G.neighborFinset v) := by
      rw [huniv]
      exact Finset.mem_univ w
    rcases Finset.mem_insert.mp hw with rfl | hmem
    · exact Or.inl (Finset.mem_singleton_self _)
    · right
      refine ⟨v, Finset.mem_singleton_self v, ?_⟩
      exact ((SimpleGraph.mem_neighborFinset G v w).mp hmem).symm
  · simp [h4]
