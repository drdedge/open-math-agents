import OMAStatements.S_mo_409634

open Set
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_409634.main := by
  intro k _ n m d L _
  rw [Ideal.radical_eq_sInf]
  ext x
  simp only [Ideal.mem_sInf, Ideal.mem_iInf, Set.mem_setOf_eq]
  constructor
  · intro hx c
    rw [Ideal.radical_eq_sInf]
    simp only [Ideal.mem_sInf, Set.mem_setOf_eq]
    rintro P ⟨hPc, hPprime⟩
    apply hx
    refine ⟨?_, hPprime⟩
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hmem : L i (c i) ∈ P := hPc (Ideal.subset_span ⟨i, rfl⟩)
    change (∏ j : Fin (d i), L i j) ∈ P
    rw [← Finset.mul_prod_erase Finset.univ (fun j => L i j) (Finset.mem_univ (c i))]
    exact P.mul_mem_right _ hmem
  · intro hx P ⟨hPspan, hPprime⟩
    have hall : ∀ i : Fin m, ∃ j : Fin (d i), L i j ∈ P := by
      intro i
      have hprod : (∏ j : Fin (d i), L i j) ∈ P := hPspan (Ideal.subset_span ⟨i, rfl⟩)
      obtain ⟨j, _, hj⟩ := hPprime.prod_mem_iff.mp hprod
      exact ⟨j, hj⟩
    choose c hc using hall
    have hxc := hx c
    rw [Ideal.radical_eq_sInf] at hxc
    simp only [Ideal.mem_sInf, Set.mem_setOf_eq] at hxc
    apply hxc
    refine ⟨?_, hPprime⟩
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hc i
