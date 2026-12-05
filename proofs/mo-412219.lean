import OMAStatements.S_mo_412219
import Mathlib

open OMA.S_mo_412219

def S412219.cst (G : Type) [Group G] : G →* (G → G) where
  toFun := fun g _ => g
  map_one' := rfl
  map_mul' := fun _ _ => rfl

theorem S412219.fgpart (G : Type) [Group G] (h : Group.FG G) : Group.FG (E G) := by
  rw [Group.fg_iff_subgroup_fg]
  obtain ⟨S0, hS0, hfin⟩ := (Subgroup.fg_iff (⊤ : Subgroup G)).1 h.out
  rw [Subgroup.fg_iff]
  refine ⟨(S412219.cst G '' S0) ∪ {fun x : G => x}, ?_, (hfin.image _).union (Set.finite_singleton _)⟩
  apply le_antisymm
  · unfold E
    apply Subgroup.closure_mono
    apply Set.union_subset_union_left
    rintro _ ⟨g, _, rfl⟩
    exact ⟨g, rfl⟩
  · unfold E
    rw [Subgroup.closure_le]
    rintro f (⟨g, rfl⟩ | hf)
    · have h1 : S412219.cst G g ∈ Subgroup.map (S412219.cst G) (Subgroup.closure S0) := by
        rw [hS0]; exact ⟨g, Subgroup.mem_top g, rfl⟩
      rw [MonoidHom.map_closure] at h1
      exact Subgroup.closure_mono Set.subset_union_left h1
    · exact Subgroup.subset_closure (Or.inr hf)

theorem OMA.solution : type_of% @OMA.S_mo_412219.main := by
  intro G _
  refine ⟨?_, S412219.fgpart G, ?_⟩
  · intro h
    infer_instance
  · intro hG f hf
    have hx : ∃ x, f.1 x ≠ 1 := by
      by_contra hcon
      push_neg at hcon
      apply hf
      apply Subtype.ext
      funext x
      exact hcon x
    obtain ⟨x, hx⟩ := hx
    obtain ⟨N, hN, hfi, hmem⟩ := hG (f.1 x) hx
    let φ : (E G) →* G := (Pi.evalMonoidHom (fun _ : G => G) x).comp (E G).subtype
    refine ⟨N.comap φ, hN.comap φ, ?_, ?_⟩
    · refine ⟨?_⟩
      rw [Subgroup.index_comap]
      exact (Subgroup.instFiniteIndex_subgroupOf N φ.range).index_ne_zero
    · intro hmem'
      exact hmem hmem'
