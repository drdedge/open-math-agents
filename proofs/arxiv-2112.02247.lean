import OMAStatements.S_arxiv_2112_02247
import Mathlib.Tactic

namespace Proof_arxiv_2112_02247

end Proof_arxiv_2112_02247

open Proof_arxiv_2112_02247 Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_02247.main := by
  intro a b γ hab hcont hterm hdisj t ht x y hxy
  rcases eq_or_lt_of_le hxy with rfl | hxy_lt
  · exact le_rfl
  have hIoo : ∀ s ∈ Ioo a b, γ x s ≤ γ y s := by
    intro s hs
    by_contra! hlt
    have hg_cont : ContinuousOn (fun u => γ y u - γ x u) (Icc s b) :=
      ((hcont y).sub (hcont x)).mono (Icc_subset_Icc hs.1.le le_rfl)
    have hgt : γ y s - γ x s < 0 := sub_neg.mpr hlt
    have hgb : 0 < γ y b - γ x b := by rw [hterm y, hterm x]; linarith
    have hzero : (0 : ℝ) ∈ Icc (γ y s - γ x s) (γ y b - γ x b) := ⟨hgt.le, hgb.le⟩
    obtain ⟨u, huI, hu0⟩ := intermediate_value_Icc hs.2.le hg_cont hzero
    have hu_ne_s : u ≠ s := fun h => by subst h; linarith
    have hu_ne_b : u ≠ b := fun h => by subst h; linarith
    have hu_gt_s : s < u := lt_of_le_of_ne huI.1 hu_ne_s.symm
    have hu_lt_b : u < b := lt_of_le_of_ne huI.2 hu_ne_b
    have heq : γ x u = γ y u := by linarith
    exact hdisj x y hxy_lt.ne u ⟨hs.1.trans hu_gt_s, hu_lt_b⟩ heq
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · rcases eq_or_lt_of_le hab with rfl | hab_lt
    · dsimp only
      rw [hterm x, hterm y]; exact hxy_lt.le
    · let seq : ℕ → ℝ := fun n => a + (b - a) / ((n : ℝ) + 2)
      have hseq_mem : ∀ n : ℕ, seq n ∈ Ioo a b := by
        intro n
        have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hpos : 0 < (b - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hab_lt) (by linarith)
        have hlt_len : (b - a) / ((n : ℝ) + 2) < b - a :=
          div_lt_self (sub_pos.mpr hab_lt) hn
        exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
      have hseq_tend : Tendsto seq atTop (𝓝[Icc a b] a) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => Ioo_subset_Icc_self (hseq_mem n)⟩
        have h0 : Tendsto (fun n : ℕ => (b - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [seq] using tendsto_const_nhds.add h0
      have hx_tend := ((hcont x) a ⟨le_rfl, hab⟩).tendsto.comp hseq_tend
      have hy_tend := ((hcont y) a ⟨le_rfl, hab⟩).tendsto.comp hseq_tend
      exact le_of_tendsto_of_tendsto hx_tend hy_tend
        (Eventually.of_forall fun n => hIoo (seq n) (hseq_mem n))
  · rcases eq_or_lt_of_le ht.2 with rfl | htb
    · dsimp only
      rw [hterm x, hterm y]; exact hxy_lt.le
    · exact hIoo t ⟨hat, htb⟩
