import OMAStatements.S_mo_374097
import Mathlib

open scoped ContDiff in
open OMA.S_mo_374097 in
theorem OMA.solution : type_of% @OMA.S_mo_374097.main := by
  intro n hn
  have hsm : ∀ e : Emb n, ContDiff ℝ ∞ (deriv e.f) := fun e =>
    (contDiff_infty_iff_deriv.1 e.smooth).2
  let sq : C(E n, ℝ) := ⟨fun v => inner ℝ v v, by fun_prop⟩
  let P : Emb n → OMA.S_mo_374097.Metric := fun e =>
    ⟨fun x => inner ℝ (deriv e.f x) (deriv e.f x), (hsm e).inner ℝ (hsm e),
      fun x => real_inner_self_pos.2 (e.regular x)⟩
  refine ⟨P, ?_, fun e x => rfl⟩
  rw [continuous_induced_rng]
  have h : (field ∘ P) = (fun p : C(ℝ, E n) × C(ℝ, E n) => sq.comp p.2) ∘ jet := by
    funext e
    ext x
    rfl
  rw [h]
  exact ((ContinuousMap.continuous_postcomp sq).comp continuous_snd).comp continuous_induced_dom
