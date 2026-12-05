import OMAStatements.S_mo_320157
import Mathlib

open OMA.S_mo_320157

theorem OMA.solution : type_of% @OMA.S_mo_320157.main := by
  intro X T one e hP he
  unfold Permutative at hP
  obtain ⟨_, _, h3⟩ := hP
  obtain ⟨n, r, h⟩ := h3 e e
  have hfix : T (e, e) = (e, e) := (he e).1
  have h2 : T^[n] (e, e) = (e, e) := Function.iterate_fixed hfix n
  rw [h2] at h
  exact (Prod.mk.inj h).1
