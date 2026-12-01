import OMAStatements.S_mo_187652

open OMA.S_mo_187652

theorem OMA.solution : type_of% @OMA.S_mo_187652.main := by
  intro n m _hn _hm f _hzeros
  constructor
  · rintro ⟨g, _hdeg, hne⟩ x hx
    by_contra hall
    push Not at hall
    apply hne x hx
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_mul, hall i, zero_mul]
  · intro hno
    refine ⟨f, fun _ => le_rfl, fun x hx => ?_⟩
    obtain ⟨i₀, hi₀⟩ := hno x hx
    rw [map_sum]
    have hpos : 0 < MvPolynomial.eval x (f i₀ * f i₀) := by
      rw [map_mul, ← sq]
      exact sq_pos_of_ne_zero hi₀
    have hge : MvPolynomial.eval x (f i₀ * f i₀) ≤
        ∑ i : Fin m, MvPolynomial.eval x (f i * f i) :=
      Finset.single_le_sum (f := fun i => MvPolynomial.eval x (f i * f i))
        (fun i _ => by rw [map_mul, ← sq]; exact sq_nonneg _)
        (Finset.mem_univ i₀)
    linarith
