import OMAStatements.S_mo_408624
import Mathlib

open MeasureTheory in
open scoped ENNReal in
open OMA.S_mo_408624 in
theorem OMA.solution : type_of% @OMA.S_mo_408624.main := by
  intro Ω _ dx n stat carrier theta psi hstat hcar
  intro μ
  have hw : Measurable (fun x => ENNReal.ofReal (Real.exp (carrier x))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hcar)
  have htilt : Measurable (tilt theta psi) := by
    have hc : Continuous (fun z : Fin n → ℝ => Real.exp ((∑ i, theta i * z i) - psi)) := by
      fun_prop
    exact ENNReal.measurable_ofReal.comp hc.measurable
  have h1 : ∀ S : Set (Fin n → ℝ), MeasurableSet S →
      μ S = ∫⁻ x in stat ⁻¹' S, ENNReal.ofReal (Real.exp (carrier x)) ∂dx := by
    intro S hS
    show Measure.map stat _ S = _
    rw [Measure.map_apply hstat hS, withDensity_apply _ (hstat hS)]
  refine ⟨h1, ?_⟩
  ext S hS
  rw [Measure.map_apply hstat hS, withDensity_apply _ (hstat hS), withDensity_apply _ hS]
  show _ = ∫⁻ a in S, tilt theta psi a ∂(Measure.map stat _)
  have hts : Measurable (fun x => tilt theta psi (stat x)) := htilt.comp hstat
  rw [setLIntegral_map hS htilt hstat,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hw hts (hstat hS)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, tilt, Function.comp]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring
