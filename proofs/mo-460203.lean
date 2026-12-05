import OMAStatements.S_mo_460203
import Mathlib

theorem B5aux_460203 {X : Type} (x y : (Fin 1 → Fin 0) → X) : x = y :=
  funext fun h => (h 0).elim0

open OMA.S_mo_460203 in
theorem OMA.solution : type_of% @OMA.S_mo_460203.main := by
  refine ⟨?_, ?_⟩
  · intro η hη
    obtain ⟨N1, N2, N3⟩ := hη
    have A : ∀ G : (Fin 1 → Fin 0) → Fin 1 ⊕ Fin 0, ∃ k, η 1 1 0 G = Sum.inl k := by
      intro G
      obtain ⟨g0, -⟩ : ∃ g : (Fin 0 → Fin 0) → Fin 1 ⊕ Fin 0, True := ⟨fun _ => Sum.inl 0, trivial⟩
      have h1 : η 1 1 0 G = _ :=
        (congrArg (η 1 1 0) (B5aux_460203 G _)).trans (N1 0 1 1 0 Fin.elim0 g0)
      rcases hL : η 0 1 0 g0 with k | k
      · rw [hL] at h1
        exact ⟨_, h1⟩
      · exact (k id).elim0
    have B : ∀ G : (Fin 1 → Fin 0) → Fin 0 ⊕ Fin 1, ∃ k, η 1 0 1 G = Sum.inr k := by
      intro G
      obtain ⟨g0, -⟩ : ∃ g : (Fin 0 → Fin 0) → Fin 0 ⊕ Fin 1, True := ⟨fun _ => Sum.inr 0, trivial⟩
      have h1 : η 1 0 1 G = _ :=
        (congrArg (η 1 0 1) (B5aux_460203 G _)).trans (N1 0 1 0 1 Fin.elim0 g0)
      rcases hL : η 0 0 1 g0 with k | k
      · exact (k id).elim0
      · rw [hL] at h1
        exact ⟨_, h1⟩
    obtain ⟨G1, -⟩ : ∃ g : (Fin 1 → Fin 0) → Fin 1 ⊕ Fin 0, True := ⟨fun h => (h 0).elim0, trivial⟩
    obtain ⟨G2, -⟩ : ∃ g : (Fin 1 → Fin 0) → Fin 0 ⊕ Fin 1, True := ⟨fun h => (h 0).elim0, trivial⟩
    obtain ⟨k1, hk1⟩ := A G1
    obtain ⟨k2, hk2⟩ := B G2
    have h3 := N3 1 1 0 1 Fin.elim0 G1
    have h2 := N2 1 0 1 1 Fin.elim0 G2
    rw [hk1] at h3
    rw [hk2] at h2
    have hh := h3.symm.trans ((congrArg (η 1 1 1) (B5aux_460203 _ _)).trans h2)
    exact Sum.inl_ne_inr hh
  · intro η hη
    obtain ⟨M1, M2, M3⟩ := hη
    have A : ∀ G : (Fin 1 → Fin 0) → Fin 1 ⊕ Fin 0, ∃ k, η 1 0 0 G = Sum.inl k := by
      intro G
      obtain ⟨g0, -⟩ : ∃ g : (Fin 1 → Fin 1) → Fin 1 ⊕ Fin 0, True := ⟨fun _ => Sum.inl 0, trivial⟩
      have h1 : η 1 0 0 G = _ :=
        (congrArg (η 1 0 0) (B5aux_460203 G _)).trans (M2 1 0 1 0 Fin.elim0 g0)
      rcases hL : η 1 1 0 g0 with k | k
      · rw [hL] at h1
        exact ⟨_, h1⟩
      · exact (k id).elim0
    have B : ∀ G : (Fin 1 → Fin 0) → Fin 1 ⊕ Fin 1, ∃ k, η 1 0 1 G = Sum.inr k := by
      intro G
      obtain ⟨g0, -⟩ : ∃ g : (Fin 0 → Fin 0) → Fin 0 ⊕ Fin 1, True := ⟨fun _ => Sum.inr 0, trivial⟩
      have h1 : η 1 0 1 G = _ :=
        (congrArg (η 1 0 1) (B5aux_460203 G _)).trans (M1 0 1 0 1 Fin.elim0 g0)
      rcases hL : η 0 0 1 g0 with k | k
      · exact (k id).elim0
      · rw [hL] at h1
        exact ⟨_, h1⟩
    obtain ⟨G1, -⟩ : ∃ g : (Fin 1 → Fin 0) → Fin 1 ⊕ Fin 0, True := ⟨fun h => (h 0).elim0, trivial⟩
    obtain ⟨k1, hk1⟩ := A G1
    have h3 := M3 1 0 0 1 Fin.elim0 G1
    rw [hk1] at h3
    obtain ⟨k2, hk2⟩ := B (fun h => Sum.map id Fin.elim0 (G1 h))
    have hh := h3.symm.trans ((congrArg (η 1 0 1) (B5aux_460203 _ _)).trans hk2)
    exact Sum.inl_ne_inr hh
