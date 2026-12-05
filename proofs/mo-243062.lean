import OMAStatements.S_mo_243062
import Mathlib

open MeasureTheory ProbabilityTheory
open OMA.S_mo_243062 in
theorem OMA.solution : type_of% @OMA.S_mo_243062.main := by
  intro V _ _ E P _ Q _ hQ
  have hF : Measure.map Prod.snd (P.compProd Q) = P.bind (fun ω => Q ω) := by
    have h := Measure.snd_compProd (μ := P) (κ := Q)
    exact h
  refine ⟨?_, ?_, ?_, ?_, hF, ?_⟩
  · intro ω v
    refine ⟨?_, ?_⟩
    · unfold transition
      exact Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
    · intro B hB
      unfold transition
      rw [Measure.map_apply measurable_subtype_coe hB]
      rfl
  · intro n
    exact measurable_pi_apply n
  · intro n
    exact (measurable_pi_apply n).comp measurable_snd
  · intro ω n h k hne
    have h1 := hQ ω n h {k} (measurableSet_singleton k)
    have h2 : history n h ∩ {x | x (n + 1) = k} = history n h ∩ {x | x (n + 1) ∈ ({k} : Set V)} := rfl
    rw [h2, h1]
    unfold transition
    rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton k)]
    have hfin : Q ω (history n h) ≠ ⊤ := measure_ne_top _ _
    first | (rw [ENNReal.div_eq_iff hne hfin, mul_comm]; rfl) | (rw [mul_comm, ENNReal.mul_div_cancel_right hne hfin]; rfl) | (rw [mul_comm, ENNReal.mul_div_assoc, ENNReal.div_self hne hfin, mul_one]; rfl)
  · intro A hA
    rw [hF, Measure.bind_apply hA (Q.measurable.aemeasurable)]
