import OMAStatements.S_mo_431308

open OMA.S_mo_431308 MeasureTheory Set Filter
open scoped Topology

private noncomputable def boxKernel (n : ℕ) (t : ℝ) : ℂ :=
  if t ∈ Ico (0 : ℝ) (1 / ((n : ℝ) + 1)) then (((n : ℝ) + 1 : ℝ) : ℂ) else 0

private lemma boxKernel_eq_indicator (n : ℕ) :
    boxKernel n = (Ico (0 : ℝ) (1 / ((n : ℝ) + 1))).indicator (fun _ => (((n : ℝ) + 1 : ℝ) : ℂ)) := by
  ext t
  simp [boxKernel, Set.indicator]

private lemma boxKernel_sub (n : ℕ) :
    Ico (0 : ℝ) (1 / ((n : ℝ) + 1)) ⊆ Ico (0 : ℝ) 1 := by
  intro t ht
  refine ⟨ht.1, lt_of_lt_of_le ht.2 ?_⟩
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  exact div_le_one_of_le₀ h1 (by positivity)

private lemma boxKernel_integrable (n : ℕ) :
    IntegrableOn (boxKernel n) (Ico (0 : ℝ) 1) := by
  rw [boxKernel_eq_indicator]
  have hmeas : MeasurableSet (Ico (0 : ℝ) (1 / ((n : ℝ) + 1))) := measurableSet_Ico
  have hconst : IntegrableOn (fun _ : ℝ => (((n : ℝ) + 1 : ℝ) : ℂ)) (Ico (0 : ℝ) 1) :=
    integrableOn_const (by simp)
  exact hconst.indicator hmeas

private lemma boxKernel_integral_one (n : ℕ) :
    (∫ t in Ico (0 : ℝ) 1, boxKernel n t) = 1 := by
  rw [boxKernel_eq_indicator, setIntegral_indicator measurableSet_Ico,
    inter_eq_right.mpr (boxKernel_sub n), setIntegral_const,
    Complex.real_smul, Measure.real, Real.volume_Ico]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdiv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  rw [sub_zero, ENNReal.toReal_ofReal hdiv_pos.le]
  norm_cast
  field_simp [hpos.ne']

private lemma boxKernel_norm_integral_one (n : ℕ) :
    (∫ t in Ico (0 : ℝ) 1, ‖boxKernel n t‖) = 1 := by
  have hnorm : (fun t => ‖boxKernel n t‖) =
      (Ico (0 : ℝ) (1 / ((n : ℝ) + 1))).indicator (fun _ => ((n : ℝ) + 1)) := by
    ext t
    simp only [boxKernel, Set.indicator]
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    · simp
  rw [hnorm, setIntegral_indicator measurableSet_Ico,
    inter_eq_right.mpr (boxKernel_sub n), setIntegral_const, smul_eq_mul,
    Measure.real, Real.volume_Ico]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdiv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  rw [sub_zero, ENNReal.toReal_ofReal hdiv_pos.le]
  field_simp [hpos.ne']

private lemma boxKernel_tail_zero {n : ℕ} {δ : ℝ} (hδ : 1 / ((n : ℝ) + 1) ≤ δ) :
    tail boxKernel n δ = 0 := by
  unfold tail
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  have ht0 : 0 ≤ t := ht.1.1
  have htd : δ < |t| := ht.2.1
  rw [abs_of_nonneg ht0] at htd
  have hnot : t ∉ Ico (0 : ℝ) (1 / ((n : ℝ) + 1)) := fun h => by linarith [h.2]
  simp only [boxKernel, if_neg hnot, norm_zero]

theorem OMA.solution : type_of% @OMA.S_mo_431308.main := by
  refine ⟨boxKernel, 1 / 2, ?_, ⟨by norm_num, by norm_num⟩, ?_⟩
  · refine ⟨boxKernel_integrable, boxKernel_integral_one,
      ⟨1, fun n => (boxKernel_norm_integral_one n).le⟩, ?_⟩
    intro δ hδ
    have hδ_pos : 0 < δ := hδ.1
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    apply boxKernel_tail_zero
    have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : 1 / δ < (n : ℝ) + 1 := by linarith
    have h2 : 1 < δ * ((n : ℝ) + 1) := by
      have := (div_lt_iff₀ hδ_pos).mp h1
      linarith
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith)
  · intro δ hδ
    have hev : ∀ᶠ n : ℕ in atTop, tail boxKernel n (δ n) = 0 := by
      filter_upwards [hδ, eventually_ge_atTop 1] with n ⟨hlo, _⟩ hn1
      apply boxKernel_tail_zero
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hrpow_le : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) := by
        calc (n : ℝ) ^ ((1 : ℝ) / 2)
            ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      have hdiv_le : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) ^ ((1 : ℝ) / 2) := by
        apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos _)
        linarith
      linarith
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
