import OMAStatements.S_mo_346952
import Mathlib

open scoped Manifold ContDiff in
open OMA.S_mo_346952 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346952.main) := by
  intro h
  letI cs : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Empty :=
    { atlas := ∅
      chartAt := fun x => x.elim
      mem_chart_source := fun x => x.elim
      chart_mem_atlas := fun x => x.elim }
  haveI hg : HasGroupoid Empty (contDiffGroupoid ∞ (𝓡 0)) :=
    ⟨fun {e e'} he _ => absurd he (Set.notMem_empty e)⟩
  haveI : IsManifold (𝓡 0) ∞ Empty := IsManifold.mk' (𝓡 0) ∞ Empty
  obtain ⟨L, Γ, H, hL⟩ := h 0 Empty
  letI := L.group
  letI := L.topologicalSpace
  obtain ⟨_, _, ⟨e⟩⟩ := hL
  exact (e.symm (Quotient.mk _ (1 : L.carrier))).elim
