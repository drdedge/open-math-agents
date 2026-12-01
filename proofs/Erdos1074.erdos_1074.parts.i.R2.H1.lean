import OMAReductions.R_Erdos1074_erdos_1074_parts_i_R2

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_Erdos1074_erdos_1074_parts_i_R2.H1 := by
  intro h
  let u : ℕ → ℝ := fun n => Erdos1074.EHSNumbers.partialDensity Set.univ n
  have hIio : ∀ n : ℕ, (Set.Iio n).ncard = n := by
    intro n
    have hset : Set.Iio n = (Finset.range n : Set ℕ) := by
      ext k; simp
    rw [hset, Set.ncard_coe_finset, Finset.card_range]
  have hu : ∀ n : ℕ, u n = ((Erdos1074.EHSNumbers ∩ Set.Iio n).ncard : ℝ) / (n : ℝ) := by
    intro n
    simp [u, Set.partialDensity, Set.inter_univ, Set.univ_inter, hIio]
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨N, hNpos, hN⟩ := h (m + 1) (Nat.succ_pos m)
    refine ⟨N, fun i hi j hj => ?_⟩
    have hstep : ∀ n ≥ N, |u N - u n| ≤ 1 / ((m : ℝ) + 1) := by
      intro n hn
      have hnpos : 0 < n := lt_of_lt_of_le hNpos hn
      have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
      have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hbd := hN n hn
      have hbdR :
          ((m : ℝ) + 1) *
            |((Erdos1074.EHSNumbers ∩ Set.Iio N).ncard : ℝ) * (n : ℝ) -
              ((Erdos1074.EHSNumbers ∩ Set.Iio n).ncard : ℝ) * (N : ℝ)| ≤
            (N : ℝ) * (n : ℝ) := by
        have h1 :
            ((((m + 1 : ℕ) : ℤ) *
              |((Erdos1074.EHSNumbers ∩ Set.Iio N).ncard : ℤ) * n -
                ((Erdos1074.EHSNumbers ∩ Set.Iio n).ncard : ℤ) * N| : ℤ) : ℝ) ≤
              (((N : ℤ) * n : ℤ) : ℝ) := by exact_mod_cast hbd
        simpa [Int.cast_abs, Nat.cast_add, Nat.cast_one] using h1
      rw [hu N, hu n]
      have hsub :
          ((Erdos1074.EHSNumbers ∩ Set.Iio N).ncard : ℝ) / (N : ℝ) -
            ((Erdos1074.EHSNumbers ∩ Set.Iio n).ncard : ℝ) / (n : ℝ) =
          (((Erdos1074.EHSNumbers ∩ Set.Iio N).ncard : ℝ) * (n : ℝ) -
            ((Erdos1074.EHSNumbers ∩ Set.Iio n).ncard : ℝ) * (N : ℝ)) /
            ((N : ℝ) * (n : ℝ)) := by
        field_simp
      rw [hsub, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) * (n : ℝ)),
        div_le_iff₀ (by positivity)]
      have hdiv :
          |((Erdos1074.EHSNumbers ∩ Set.Iio N).ncard : ℝ) * (n : ℝ) -
            ((Erdos1074.EHSNumbers ∩ Set.Iio n).ncard : ℝ) * (N : ℝ)| ≤
          ((N : ℝ) * (n : ℝ)) / ((m : ℝ) + 1) := by
        rw [le_div_iff₀ hmpos]; linarith
      calc
        |((Erdos1074.EHSNumbers ∩ Set.Iio N).ncard : ℝ) * (n : ℝ) -
            ((Erdos1074.EHSNumbers ∩ Set.Iio n).ncard : ℝ) * (N : ℝ)|
            ≤ ((N : ℝ) * (n : ℝ)) / ((m : ℝ) + 1) := hdiv
        _ = 1 / ((m : ℝ) + 1) * ((N : ℝ) * (n : ℝ)) := by ring
    rw [Real.dist_eq]
    have hi' := hstep i hi
    have hj' := hstep j hj
    have htri : |u i - u j| ≤ |u N - u i| + |u N - u j| := by
      calc |u i - u j| = |(u i - u N) + (u N - u j)| := by ring_nf
        _ ≤ |u i - u N| + |u N - u j| := abs_add_le _ _
        _ = |u N - u i| + |u N - u j| := by rw [abs_sub_comm]
    have hm' : 1 / ((m : ℝ) + 1) < ε / 2 := by simpa [Nat.cast_add, Nat.cast_one] using hm
    linarith
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨c, hc⟩
