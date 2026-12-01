import OMAReductions.R_oeis_a087982_R1
import Mathlib

open OMA.S_oeis_a087982

theorem OMA.solution : OMA.R_oeis_a087982_R1.H1 := by
  intro n hn
  refine ⟨kraeuterMatrix n, ?_, ?_, rfl⟩
  · intro i j
    simp only [kraeuterMatrix, Matrix.of_apply]
    split_ifs <;> simp
  · intro hdet
    let AQ : Matrix (Fin n) (Fin n) ℚ := (kraeuterMatrix n).map (Int.castRingHom ℚ)
    have hdetQ : AQ.det = 0 := by
      change (RingHom.mapMatrix (Int.castRingHom ℚ) (kraeuterMatrix n)).det = 0
      rw [← RingHom.map_det, hdet, map_zero]
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ
    have hlast_idx : n - 1 < n := by omega
    let last : Fin n := ⟨n - 1, hlast_idx⟩
    have hsum0 : ∑ j : Fin n, v j = 0 := by
      have h := congrFun hv_mul last
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, AQ, Matrix.map_apply, kraeuterMatrix,
        Matrix.of_apply, Int.coe_castRingHom] at h
      have h1 : ∀ j : Fin n, ¬ (last = j ∧ last.val + 1 < n) := fun j h' => by
        have : last.val = n - 1 := rfl
        omega
      simpa [h1] using h
    have hv_lt : ∀ i : Fin n, i.val + 1 < n → v i = 0 := by
      intro i hi
      have h := congrFun hv_mul i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, AQ, Matrix.map_apply, kraeuterMatrix,
        Matrix.of_apply, Int.coe_castRingHom] at h
      have hrow : ∑ j : Fin n, (↑(if i = j ∧ i.val + 1 < n then (-1 : ℤ) else 1) : ℚ) * v j =
          (∑ j : Fin n, v j) - 2 * v i := by
        have hterm : ∀ j : Fin n,
            (↑(if i = j ∧ i.val + 1 < n then (-1 : ℤ) else 1) : ℚ) * v j =
              v j - (if j = i then 2 * v i else 0) := fun j => by
          by_cases hji : j = i
          · subst hji; simp [hi]; ring
          · have hij : i ≠ j := Ne.symm hji
            simp [hij, hji]
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp
      rw [hrow, hsum0] at h
      linarith
    have hv_last : v last = 0 := by
      have hsplit : ∑ j : Fin n, v j = v last + ∑ j ∈ Finset.univ.erase last, v j := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ last)]
      have hrest : ∑ j ∈ Finset.univ.erase last, v j = 0 := by
        refine Finset.sum_eq_zero fun j hj => hv_lt j ?_
        have hne : j ≠ last := (Finset.mem_erase.mp hj).1
        have hval : j.val ≠ n - 1 := fun heq => hne (Fin.ext heq)
        omega
      linarith
    apply hv_ne
    ext i
    by_cases hi : i.val + 1 < n
    · exact hv_lt i hi
    · have hi2 : i.val < n := i.isLt
      have : i = last := Fin.ext (show i.val = n - 1 by omega)
      rw [this]; exact hv_last
