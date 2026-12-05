import OMAStatements.S_arxiv_2010_13759
import Mathlib.Tactic

namespace Proof_arxiv_2010_13759

lemma isClosed_range_intCast : IsClosed (Set.range (Int.cast : ℤ → ℝ)) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  let n : ℤ := Int.floor x
  have hle : (n : ℝ) ≤ x := Int.floor_le x
  have hlt_top : x < (n : ℝ) + 1 := Int.lt_floor_add_one x
  have hne : x ≠ (n : ℝ) := fun h => hx ⟨n, h.symm⟩
  have hlt_bot : (n : ℝ) < x := lt_of_le_of_ne hle hne.symm
  refine ⟨Set.Ioo (n : ℝ) ((n : ℝ) + 1), ?_, isOpen_Ioo, ⟨hlt_bot, hlt_top⟩⟩
  rintro y ⟨hy1, hy2⟩ ⟨m, rfl⟩
  have hnm : n < m := by exact_mod_cast hy1
  have hmn : m < n + 1 := by exact_mod_cast hy2
  omega

end Proof_arxiv_2010_13759

open Proof_arxiv_2010_13759 OMA.S_arxiv_2010_13759

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_13759.main := by
  intro m n ℓ c hℓ
  have hℓc : ((ℓ : ℂ) / 2) ≠ 0 := by
    have : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
    exact div_ne_zero this two_ne_zero
  have hclosed : ∀ ij : Fin m × Fin n, IsClosed (exceptional m n ℓ c ij) := by
    intro ij
    let φ : ℂ → ℝ × ℝ := fun w =>
      let q := (w + rootOffset m n c ij) / ((ℓ : ℂ) / 2)
      (q.im, q.re)
    have hcont : Continuous φ := by
      have hq : Continuous fun w : ℂ => (w + rootOffset m n c ij) / ((ℓ : ℂ) / 2) :=
        (continuous_id.add continuous_const).div_const _
      exact (Complex.continuous_im.comp hq).prodMk (Complex.continuous_re.comp hq)
    have hpre : exceptional m n ℓ c ij = φ ⁻¹' (({0} : Set ℝ) ×ˢ Set.range (Int.cast : ℤ → ℝ)) := by
      ext w
      simp only [exceptional, Set.mem_range, Set.mem_preimage, Set.mem_prod,
        Set.mem_singleton_iff, φ]
      constructor
      · rintro ⟨z, rfl⟩
        have hq : (((ℓ : ℂ) / 2 * z - rootOffset m n c ij + rootOffset m n c ij) /
            ((ℓ : ℂ) / 2)) = (z : ℂ) := by
          rw [sub_add_cancel, mul_div_cancel_left₀ _ hℓc]
        rw [hq]
        exact ⟨Complex.intCast_im z, z, Complex.intCast_re z⟩
      · rintro ⟨him, z, hre⟩
        have hq : (w + rootOffset m n c ij) / ((ℓ : ℂ) / 2) = (z : ℂ) := by
          apply Complex.ext
          · simpa [Complex.intCast_re] using hre.symm
          · simpa [Complex.intCast_im] using him
        refine ⟨z, ?_⟩
        calc ((ℓ : ℂ) / 2) * z - rootOffset m n c ij
            = ((ℓ : ℂ) / 2) * ((w + rootOffset m n c ij) / ((ℓ : ℂ) / 2)) -
                rootOffset m n c ij := by rw [hq]
          _ = w := by rw [mul_div_cancel₀ _ hℓc]; ring
    rw [hpre]
    exact (isClosed_singleton.prod isClosed_range_intCast).preimage hcont
  have hunion_closed : IsClosed (⋃ ij : Fin m × Fin n, exceptional m n ℓ c ij) :=
    isClosed_iUnion_of_finite hclosed
  have hcount : (⋃ ij : Fin m × Fin n, exceptional m n ℓ c ij).Countable := by
    refine Set.countable_iUnion fun ij => ?_
    exact Set.countable_range _
  refine ⟨?_, ?_⟩
  · unfold typicalParameters
    exact hunion_closed.isOpen_compl
  · unfold typicalParameters
    exact hcount.dense_compl ℝ
