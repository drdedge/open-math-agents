import OMAStatements.S_mo_503739
import Mathlib

open OMA.S_mo_503739 in
theorem OMA.solution : type_of% @OMA.S_mo_503739.main := by
  intro L M _ _ _ _ _ _ G _ pb
  intro K
  let ι : K →ₗ[ℝ] L := (K.incl : K →ₗ[ℝ] L)
  obtain ⟨p, hp⟩ := ι.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun a b h => Subtype.ext h))
  have hpι : ∀ y : K, p (ι y) = y := fun y => LinearMap.congr_fun hp y
  refine ⟨fun n => { toFun := fun f => f.compLinearMap ι, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, ?_, ?_, ?_⟩
  · intro n g
    refine ⟨g.compLinearMap p, ?_⟩
    ext x
    show g (fun i => p (ι (x i))) = g x
    simp only [hpι]
  · intro n f x
    rfl
  · intro n f x
    cases n with
    | zero => rfl
    | succ n =>
      show actionSum (f.compLinearMap ι) x + bracketSum (f.compLinearMap ι) x
        = actionSum f (fun i => (x i : L)) + bracketSum f (fun i => (x i : L))
      have h1 : actionSum (f.compLinearMap ι) x = actionSum f (fun i => (x i : L)) := rfl
      rw [h1]
      congr 1
      unfold bracketSum
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · congr 1
        show f (fun m => ι ((Fin.cons ⁅x i, x (i.succAbove j)⁆ (fun k => x (i.succAbove (j.succAbove k))) : Fin (n + 1) → K) m)) = _
        congr 1
        funext m
        refine Fin.cases ?_ (fun k => ?_) m
        · simp [ι]
        · simp [ι]
      · rfl
