import OMAStatements.S_mo_505910
import Mathlib

namespace Aux505910

open OMA.S_mo_505910 MvPowerSeries

lemma d00 : MvPowerSeries.pderiv ℂ (0 : Fin 2) (x : R) = 1 := MvPowerSeries.pderiv_X_self
lemma d11 : MvPowerSeries.pderiv ℂ (1 : Fin 2) (y : R) = 1 := MvPowerSeries.pderiv_X_self
lemma d01 : MvPowerSeries.pderiv ℂ (0 : Fin 2) (y : R) = 0 :=
  MvPowerSeries.pderiv_X_of_ne (by decide)
lemma d10 : MvPowerSeries.pderiv ℂ (1 : Fin 2) (x : R) = 0 :=
  MvPowerSeries.pderiv_X_of_ne (by decide)

lemma m12 : minor (x ^ 2) (y ^ 2) = 4 * x * y := by
  simp only [minor, MvPowerSeries.pderiv_pow, d00, d11, d01, d10]
  norm_num
  ring

lemma m13 : minor (x ^ 2) (x * y ^ 2) = 4 * x ^ 2 * y := by
  simp only [minor, MvPowerSeries.pderiv_pow, Derivation.leibniz, d00, d11, d01, d10]
  norm_num
  ring

lemma m23 : minor (y ^ 2) (x * y ^ 2) = -2 * y ^ 3 := by
  simp only [minor, MvPowerSeries.pderiv_pow, Derivation.leibniz, d00, d11, d01, d10]
  norm_num
  ring

lemma J2 : Jac ![x ^ 2, y ^ 2] = Ideal.span {4 * x * y} := by
  apply le_antisymm
  · refine Ideal.span_le.2 ?_
    rintro p ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (show minor (x ^ 2) (y ^ 2) ∈ _; rw [m12]; exact Ideal.subset_span rfl)
  · refine Ideal.span_le.2 ?_
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    rw [← m12]
    exact Ideal.subset_span ⟨0, 1, by decide, rfl⟩

lemma J3 : Jac ![x ^ 2, y ^ 2, x * y ^ 2] =
    Ideal.span {4 * x * y, 4 * x ^ 2 * y, -2 * y ^ 3} := by
  apply le_antisymm
  · refine Ideal.span_le.2 ?_
    rintro p ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · show minor (x ^ 2) (y ^ 2) ∈ _
      rw [m12]; exact Ideal.subset_span (by simp)
    · show minor (x ^ 2) (x * y ^ 2) ∈ _
      rw [m13]; exact Ideal.subset_span (by simp)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · show minor (y ^ 2) (x * y ^ 2) ∈ _
      rw [m23]; exact Ideal.subset_span (by simp)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
  · refine Ideal.span_le.2 ?_
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · rw [← m12]; exact Ideal.subset_span ⟨0, 1, by decide, rfl⟩
    · rw [← m13]; exact Ideal.subset_span ⟨0, 2, by decide, rfl⟩
    · rw [← m23]; exact Ideal.subset_span ⟨1, 2, by decide, rfl⟩

lemma notmem : (-2 * y ^ 3 : R) ∉ Ideal.span ({4 * x * y} : Set R) := by
  intro h
  rw [Ideal.mem_span_singleton] at h
  have hx : (MvPowerSeries.X 0 : R) ∣ -2 * y ^ 3 :=
    Dvd.dvd.trans ⟨4 * y, by ring⟩ h
  have h0 := (MvPowerSeries.X_dvd_iff.1 hx) (Finsupp.single 1 3) (by simp)
  have e : (-2 * y ^ 3 : R) = MvPowerSeries.C (-2 : ℂ) * MvPowerSeries.X 1 ^ 3 := by
    rw [map_neg, map_ofNat]
  rw [e, MvPowerSeries.coeff_C_mul, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_same] at h0
  norm_num at h0

end Aux505910

open OMA.S_mo_505910 in
theorem OMA.solution : type_of% @OMA.S_mo_505910.main := by
  refine ⟨?_, Aux505910.J2, Aux505910.J3, ?_⟩
  · apply le_antisymm
    · exact Ideal.span_mono (by intro a ha; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢; tauto)
    · refine Ideal.span_le.2 ?_
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [Aux505910.J2, Aux505910.J3]
    refine lt_of_le_of_ne (Ideal.span_mono (by intro a ha; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢; tauto)) ?_
    intro h
    apply Aux505910.notmem
    rw [h]
    exact Ideal.subset_span (by simp)
