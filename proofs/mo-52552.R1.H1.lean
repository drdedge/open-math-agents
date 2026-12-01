import OMAReductions.R_mo_52552_R1

open scoped TensorProduct

theorem OMA.solution : OMA.R_mo_52552_R1.H1 := by
  intro G _ _ hsolv hH1
  have e1 : groupHomology (Rep.trivial ℤ G ℤ) 1 ≃+
      Additive (Abelianization G) ⊗[ℤ] (Rep.trivial ℤ G ℤ) :=
    groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)
  have e2 : Additive (Abelianization G) ⊗[ℤ] (Rep.trivial ℤ G ℤ) ≃ₗ[ℤ] Additive (Abelianization G) :=
    TensorProduct.rid ℤ (Additive (Abelianization G))
  have hsub_add : Subsingleton (Additive (Abelianization G)) :=
    (e1.toEquiv.trans e2.toEquiv).symm.subsingleton
  have hsub_ab : Subsingleton (Abelianization G) :=
    Additive.ofMul.subsingleton
  have hcomm_top : commutator G = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have h1 : Abelianization.of g = 1 := Subsingleton.elim _ _
    exact (QuotientGroup.eq_one_iff g).mp h1
  have hder_top : ∀ n : ℕ, derivedSeries G n = ⊤ := by
    intro n
    induction n with
    | zero => exact derivedSeries_zero G
    | succ n ih =>
      rw [derivedSeries_succ, ih]
      exact hcomm_top
  obtain ⟨n, hn⟩ := hsolv
  have htop_bot : (⊤ : Subgroup G) = ⊥ := (hder_top n).symm.trans hn
  refine ⟨fun x y => ?_⟩
  have hx : x ∈ (⊥ : Subgroup G) := htop_bot ▸ Subgroup.mem_top x
  have hy : y ∈ (⊥ : Subgroup G) := htop_bot ▸ Subgroup.mem_top y
  rw [Subgroup.mem_bot] at hx hy
  rw [hx, hy]
