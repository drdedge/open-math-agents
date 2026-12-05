import OMAStatements.S_arxiv_2409_15691

namespace Aux_arxiv_2409_15691

theorem perm2 : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide

theorem img (e : Fin 2 → ℕ) :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))).image (fun σ : Equiv.Perm (Fin 2) => e ∘ ⇑σ)
      = {e, e ∘ ⇑(Equiv.swap (0 : Fin 2) 1)} := by
  ext d
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨σ, rfl⟩
    rcases perm2 σ with rfl | rfl
    · left; rfl
    · right; rfl
  · rintro (rfl | rfl)
    · exact ⟨1, rfl⟩
    · exact ⟨_, rfl⟩

theorem mval (e : Fin 2 → ℕ) :
    OMA.S_arxiv_2409_15691.m e (fun _ => (1 : ℚ)) = if e 0 = e 1 then 1 else 2 := by
  unfold OMA.S_arxiv_2409_15691.m
  rw [img]
  simp only [one_pow, Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  split_ifs with h
  · have : e ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = e := by
      funext i
      fin_cases i <;> simp [h]
    rw [this]
    simp
  · have : e ≠ e ∘ ⇑(Equiv.swap (0 : Fin 2) 1) := by
      intro hh
      apply h
      have := congrFun hh 0
      simpa using this
    rw [Finset.card_pair this]
    norm_num

theorem es (j : ℕ) :
    MvPolynomial.eval (fun _ : Fin 2 => (1 : ℚ)) (MvPolynomial.esymm (Fin 2) ℚ j)
      = (Nat.choose 2 j : ℚ) := by
  simp [MvPolynomial.esymm, Finset.card_powersetCard]

theorem key :
    ∑ k ∈ Finset.range 3,
      (-1 : ℚ) ^ (2 - k) *
        MvPolynomial.eval (fun _ : Fin 2 => (1 : ℚ)) (MvPolynomial.esymm (Fin 2) ℚ (2 - k)) *
        OMA.S_arxiv_2409_15691.m (Fin.cons k (fun _ : Fin 1 => 0) : Fin 2 → ℕ)
          (fun _ => (1 : ℚ)) = -1 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, mval, es, Fin.cons_zero,
    Fin.cons_one]
  norm_num [Nat.choose]

end Aux_arxiv_2409_15691

open OMA.S_arxiv_2409_15691 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2409_15691.main) := by
  intro h
  have h1 : ∑ k ∈ Finset.range 3,
      (-1 : ℚ) ^ (2 - k) *
        MvPolynomial.eval (fun _ : Fin 2 => (1 : ℚ)) (MvPolynomial.esymm (Fin 2) ℚ (2 - k)) *
        OMA.S_arxiv_2409_15691.m (Fin.cons k (fun _ : Fin 1 => 0) : Fin 2 → ℕ)
          (fun _ => (1 : ℚ)) = 0 :=
    h 1 (fun _ => 0) (fun _ _ _ => le_rfl) (fun _ => 1)
  rw [Aux_arxiv_2409_15691.key] at h1
  norm_num at h1
