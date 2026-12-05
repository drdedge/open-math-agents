import OMAStatements.S_arxiv_2209_07352
import Mathlib.Tactic

namespace Proof_arxiv_2209_07352

open scoped ContDiff Topology
open MeasureTheory Set Filter

lemma hasDerivWithinAt_of_subsingleton {I : Set ℝ} (hI : I.Subsingleton)
    {f : ℝ → ℝ} {f' z : ℝ} (hz : z ∈ I) : HasDerivWithinAt f f' I z := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hdiff : I \ {z} = ∅ := Set.diff_eq_empty.mpr fun _ hx => hI hx hz
  rw [hdiff, nhdsWithin_empty]
  exact tendsto_bot

end Proof_arxiv_2209_07352

open Proof_arxiv_2209_07352
open scoped ContDiff Topology
open MeasureTheory Set Filter

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_07352.main := by
  intro B I hI h0 V hV
  by_cases hI_sub : I.Subsingleton
  · refine ⟨fun _ => 0, contDiff_const.contDiffOn, fun z hz => ?_⟩
    exact hasDerivWithinAt_of_subsingleton hI_sub hz
  · have hI_nt : I.Nontrivial := not_subsingleton_iff.mp hI_sub
    obtain ⟨a, ha⟩ := hI_nt.nonempty
    let g : ℝ → ℝ := fun t => V t * t ^ B
    let F : ℝ → ℝ := fun x => ∫ t in a..x, g t
    let U : ℝ → ℝ := fun x => F x / x ^ (B + 1)
    have hg_smooth : ContDiffOn ℝ ∞ g I := hV.mul (contDiffOn_id.pow B)
    have hg_cont : ContinuousOn g I := hg_smooth.continuousOn
    have hF_deriv : ∀ z ∈ I, HasDerivWithinAt F (g z) I z := by
      intro z hz
      have hf_int : IntervalIntegrable g volume a z :=
        (hg_cont.mono (hI.uIcc_subset ha hz)).intervalIntegrable
      by_cases hy : ∃ y ∈ I, y < z
      · obtain ⟨y, hyI, hyz⟩ := hy
        by_cases hw : ∃ w ∈ I, z < w
        · obtain ⟨w, hwI, hzw⟩ := hw
          have hIoo_sub : Ioo y w ⊆ I :=
            Ioo_subset_Icc_self.trans (hI.out hyI hwI)
          have hmeas : StronglyMeasurableAtFilter g (𝓝 z) volume :=
            ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg_cont.mono hIoo_sub) z
              ⟨hyz, hzw⟩
          have hcont : ContinuousAt g z :=
            (hg_cont z hz).continuousAt (Filter.mem_of_superset (Ioo_mem_nhds hyz hzw) hIoo_sub)
          exact (intervalIntegral.integral_hasDerivAt_right hf_int hmeas hcont).hasDerivWithinAt
        · have hI_sub_Iic : I ⊆ Iic z := fun w hwI => le_of_not_gt fun hlt => hw ⟨w, hwI, hlt⟩
          have hIoc_sub : Ioc y z ⊆ I :=
            Ioc_subset_Icc_self.trans (hI.out hyI hz)
          have hmeas : StronglyMeasurableAtFilter g (𝓝[≤] z) volume :=
            ⟨Ioc y z, Ioc_mem_nhdsLE hyz, (hg_cont.mono hIoc_sub).aestronglyMeasurable measurableSet_Ioc⟩
          have hcont : ContinuousWithinAt g (Iic z) z :=
            (hg_cont z hz).mono_of_mem_nhdsWithin
              (Filter.mem_of_superset (Ioc_mem_nhdsLE hyz) hIoc_sub)
          exact (intervalIntegral.integral_hasDerivWithinAt_right hf_int hmeas hcont).mono hI_sub_Iic
      · have hI_sub_Ici : I ⊆ Ici z := fun y hyI => le_of_not_gt fun hlt => hy ⟨y, hyI, hlt⟩
        obtain ⟨w, hwI, hne⟩ := hI_nt.exists_ne z
        have hzw : z < w := lt_of_le_of_ne (hI_sub_Ici hwI) hne.symm
        have hIoo_sub : Ioo z w ⊆ I :=
          Ioo_subset_Icc_self.trans (hI.out hz hwI)
        have hIco_sub : Ico z w ⊆ I :=
          Ico_subset_Icc_self.trans (hI.out hz hwI)
        have hmeas : StronglyMeasurableAtFilter g (𝓝[>] z) volume :=
          ⟨Ioo z w, Ioo_mem_nhdsGT hzw, (hg_cont.mono hIoo_sub).aestronglyMeasurable measurableSet_Ioo⟩
        have hcont : ContinuousWithinAt g (Ioi z) z :=
          (hg_cont z hz).mono_of_mem_nhdsWithin
            (Filter.mem_of_superset (Ioo_mem_nhdsGT hzw) hIoo_sub)
        have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Ici z) (t := Ioi z)
          hf_int hmeas hcont
        exact hd.mono hI_sub_Ici
    have hF_smooth : ContDiffOn ℝ ∞ F I := by
      intro z hz
      have hsub_smooth : ∀ tmin tmax : ℝ, Icc tmin tmax ⊆ I → z ∈ Icc tmin tmax →
          Icc tmin tmax ∈ 𝓝[I] z → ContDiffWithinAt ℝ ∞ F I z := by
        intro tmin tmax hJ_sub hzJ hJ_nhds
        let f_vec : ℝ → ℝ → ℝ := fun t _ => g t
        have hf_vec : ContDiffOn ℝ ∞ (Function.uncurry f_vec) ((Icc tmin tmax) ×ˢ univ) := by
          change ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1) ((Icc tmin tmax) ×ˢ univ)
          exact (hg_smooth.mono hJ_sub).comp contDiffOn_fst fun p hp => hp.1
        have hα : ∀ t ∈ Icc tmin tmax, HasDerivWithinAt F (f_vec t (F t)) (Icc tmin tmax) t :=
          fun t ht => (hF_deriv t (hJ_sub ht)).mono hJ_sub
        have hcd := ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt hf_vec hα (fun _ _ => mem_univ _)
        exact (hcd z hzJ).mono_of_mem_nhdsWithin hJ_nhds
      by_cases hy : ∃ y ∈ I, y < z
      · obtain ⟨y, hyI, hyz⟩ := hy
        by_cases hw : ∃ w ∈ I, z < w
        · obtain ⟨w, hwI, hzw⟩ := hw
          exact hsub_smooth y w (hI.out hyI hwI) ⟨hyz.le, hzw.le⟩
            (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hyz hzw))
        · have hI_sub_Iic : I ⊆ Iic z := fun w hwI => le_of_not_gt fun hlt => hw ⟨w, hwI, hlt⟩
          have hnhds : Icc y z ∈ 𝓝[I] z := by
            refine Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
              (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hyz))) ?_
            rintro x ⟨hxI, hxy⟩
            exact ⟨hxy, hI_sub_Iic hxI⟩
          exact hsub_smooth y z (hI.out hyI hz) ⟨hyz.le, le_rfl⟩ hnhds
      · have hI_sub_Ici : I ⊆ Ici z := fun y hyI => le_of_not_gt fun hlt => hy ⟨y, hyI, hlt⟩
        obtain ⟨w, hwI, hne⟩ := hI_nt.exists_ne z
        have hzw : z < w := lt_of_le_of_ne (hI_sub_Ici hwI) hne.symm
        have hnhds : Icc z w ∈ 𝓝[I] z := by
          refine Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hzw))) ?_
          rintro x ⟨hxI, hxw⟩
          exact ⟨hI_sub_Ici hxI, hxw⟩
        exact hsub_smooth z w (hI.out hz hwI) ⟨le_rfl, hzw.le⟩ hnhds
    have hU_smooth : ContDiffOn ℝ ∞ U I :=
      hF_smooth.div (contDiffOn_id.pow (B + 1)) fun z hz =>
        pow_ne_zero _ fun hz0 => h0 (hz0 ▸ hz)
    refine ⟨U, hU_smooth, fun z hz => ?_⟩
    refine (hF_deriv z hz).congr (fun x hx => ?_) ?_
    · have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
      simp only [U]
      exact div_mul_cancel₀ (F x) (pow_ne_zero (B + 1) hx0)
    · have hz0 : z ≠ 0 := fun h => h0 (h ▸ hz)
      simp only [U]
      exact div_mul_cancel₀ (F z) (pow_ne_zero (B + 1) hz0)
