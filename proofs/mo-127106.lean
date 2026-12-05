import OMAStatements.S_mo_127106
import Mathlib

open OMA.S_mo_127106

/-- abelian detector: x ↦ generator, y ↦ 1 -/
noncomputable def S127106.ab : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift (fun i : Fin 2 => if i = 0 then Multiplicative.ofAdd (1 : ℤ) else 1)

/-- nonabelian detector -/
def S127106.na : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
  FreeGroup.lift (fun i : Fin 2 => if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2)

theorem S127106.ab_c : S127106.ab c = 1 := by
  simp [S127106.ab, c, x, y]

theorem S127106.ab_w : S127106.ab w = Multiplicative.ofAdd (1 : ℤ) := by
  simp [S127106.ab, w, x, y]

theorem S127106.ne : Multiplicative.ofAdd (1 : ℤ) ≠ 1 := by
  intro h
  have := congrArg Multiplicative.toAdd h
  simp at this

theorem S127106.aux {G : Type} [Group G] (a b : G) (n : ℕ) (v : G) (hv : v = a * b ^ n) :
    a * b * a⁻¹ * b⁻¹ ∈ Subgroup.normalClosure ({v} : Set G) := by
  have hw : v ∈ Subgroup.normalClosure ({v} : Set G) :=
    Subgroup.subset_normalClosure (Set.mem_singleton v)
  have hn : (Subgroup.normalClosure ({v} : Set G)).Normal :=
    Subgroup.normalClosure_normal
  have h2 : b * v⁻¹ * b⁻¹ ∈ Subgroup.normalClosure ({v} : Set G) :=
    hn.conj_mem _ (inv_mem hw) b
  have h3 : a * b * a⁻¹ * b⁻¹ = v * (b * v⁻¹ * b⁻¹) := by
    rw [hv]
    group
  rw [h3]
  exact mul_mem hw h2

theorem OMA.solution: type_of% @OMA.S_mo_127106.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact S127106.aux x y 2013 w rfl
  · intro h
    have h1 : S127106.na c = 1 := by rw [h, map_one]
    have h2 : S127106.na c ≠ 1 := by
      simp only [S127106.na, c, x, y, map_mul, map_inv, FreeGroup.lift_apply_of]
      decide
    exact h2 h1
  · intro h
    obtain ⟨g, hg⟩ := isConj_iff.1 h
    have := congrArg S127106.ab hg
    simp only [map_mul, map_inv, S127106.ab_c, S127106.ab_w] at this
    simp at this
    exact S127106.ne this.symm
  · intro h
    obtain ⟨g, hg⟩ := isConj_iff.1 h
    have := congrArg S127106.ab hg
    simp only [map_mul, map_inv, S127106.ab_c, S127106.ab_w] at this
    simp at this
