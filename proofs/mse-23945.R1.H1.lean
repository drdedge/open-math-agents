import OMAReductions.R_mse_23945_R1
import Mathlib

namespace OMA_mse_23945_R1_H1

private lemma induce_neighborSet_ncard_lt_iff {V : Type} [Fintype V]
    (K : SimpleGraph V) (r : ℕ) (hreg : ∀ x : V, (K.neighborSet x).ncard = r)
    (v u : V) (huv : u ≠ v) :
    ((K.induce {x : V | x ≠ v}).neighborSet ⟨u, huv⟩).ncard < r ↔ K.Adj u v := by
  have himg : Subtype.val '' ((K.induce {x : V | x ≠ v}).neighborSet ⟨u, huv⟩) =
      K.neighborSet u \ {v} := by
    ext w
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj,
      Set.mem_diff, Set.mem_singleton_iff, Subtype.exists]
    constructor
    · rintro ⟨x, hx, hadj, rfl⟩
      exact ⟨hadj, hx⟩
    · rintro ⟨hadj, hne⟩
      exact ⟨w, hne, hadj, rfl⟩
  have hncard : ((K.induce {x : V | x ≠ v}).neighborSet ⟨u, huv⟩).ncard =
      (K.neighborSet u \ {v}).ncard := by
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  rw [hncard]
  have hfin : (K.neighborSet u).Finite := Set.toFinite _
  by_cases hadj : K.Adj u v
  · have hmem : v ∈ K.neighborSet u := hadj
    have hdiff : (K.neighborSet u \ {v}).ncard + 1 = (K.neighborSet u).ncard := by
      have hsub : {v} ⊆ K.neighborSet u := Set.singleton_subset_iff.mpr hmem
      have h := Set.ncard_diff_add_ncard_of_subset hsub hfin
      simpa using h
    rw [hreg u] at hdiff
    constructor
    · intro _; exact hadj
    · intro _; omega
  · have hnmem : v ∉ K.neighborSet u := hadj
    have hdiff : K.neighborSet u \ {v} = K.neighborSet u :=
      Set.diff_singleton_eq_self hnmem
    rw [hdiff, hreg u]
    simp [hadj]

private lemma iso_neighborSet_ncard {α β : Type} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} (φ : G ≃g H) (x : α) :
    (G.neighborSet x).ncard = (H.neighborSet (φ x)).ncard := by
  have himg : (φ : α → β) '' G.neighborSet x = H.neighborSet (φ x) := by
    ext y
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact φ.map_rel_iff.mpr hz
    · intro hy
      refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
      rw [← φ.map_rel_iff, φ.apply_symm_apply]
      exact hy
  rw [← himg, Set.ncard_image_of_injective _ φ.injective]

end OMA_mse_23945_R1_H1

theorem OMA.solution : OMA.R_mse_23945_R1.H1 := by
  classical
  intro V _ hcard G H r hG hH ⟨σ, hdeck⟩
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hne
  obtain ⟨φ⟩ := hdeck v
  let toFun : V → V := fun x =>
    if hx : x = v then σ v else (φ ⟨x, hx⟩).1
  let invFun : V → V := fun y =>
    if hy : y = σ v then v else (φ.symm ⟨y, hy⟩).1
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    dsimp only [toFun, invFun]
    by_cases hx : x = v
    · simp [hx]
    · simp only [dif_neg hx]
      have hne' : (φ ⟨x, hx⟩).1 ≠ σ v := (φ ⟨x, hx⟩).2
      simp only [dif_neg hne', Subtype.coe_eta, RelIso.symm_apply_apply]
  have hright : Function.RightInverse invFun toFun := by
    intro y
    dsimp only [toFun, invFun]
    by_cases hy : y = σ v
    · simp [hy]
    · simp only [dif_neg hy]
      have hne' : (φ.symm ⟨y, hy⟩).1 ≠ v := (φ.symm ⟨y, hy⟩).2
      simp only [dif_neg hne', Subtype.coe_eta, RelIso.apply_symm_apply]
  let ψ : V ≃ V := ⟨toFun, invFun, hleft, hright⟩
  have hψ_v : ψ v = σ v := by simp [ψ, toFun]
  have hψ_ne : ∀ {x : V} (hx : x ≠ v), ψ x = (φ ⟨x, hx⟩).1 := fun hx => by
    simp [ψ, toFun, hx]
  have hadj_v : ∀ {x : V} (hx : x ≠ v), G.Adj x v ↔ H.Adj (ψ x) (σ v) := fun {x} hx => by
    have h1 := OMA_mse_23945_R1_H1.induce_neighborSet_ncard_lt_iff G r hG v x hx
    have h2 := OMA_mse_23945_R1_H1.induce_neighborSet_ncard_lt_iff H r hH (σ v) (φ ⟨x, hx⟩).1 (φ ⟨x, hx⟩).2
    have h3 := OMA_mse_23945_R1_H1.iso_neighborSet_ncard φ ⟨x, hx⟩
    rw [hψ_ne hx, ← h1, ← h2]
    simp only [Subtype.coe_eta]
    rw [h3]
  refine ⟨⟨ψ, ?_⟩⟩
  intro x y
  by_cases hx : x = v
  · subst hx
    by_cases hy : y = x
    · subst hy; simp
    · rw [hψ_v, G.adj_comm, H.adj_comm]
      exact (hadj_v hy).symm
  · by_cases hy : y = v
    · subst hy
      rw [hψ_v]
      exact (hadj_v hx).symm
    · rw [hψ_ne hx, hψ_ne hy]
      exact (φ.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩))
