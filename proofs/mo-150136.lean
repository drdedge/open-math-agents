import OMAStatements.S_mo_150136

open FirstOrder FirstOrder.Language Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_150136.main := by
  refine ⟨?_, ?_⟩
  · intro L M _ _
    constructor
    · intro hcat N _ _ hcard hMN
      have hNmod : N ⊨ L.completeTheory M := by
        rw [Theory.model_iff_subset_completeTheory]
        exact hMN.subset
      haveI : N ⊨ L.completeTheory M := hNmod
      exact hcat (Theory.ModelType.of (L.completeTheory M) M)
        (Theory.ModelType.of (L.completeTheory M) N) rfl hcard
    · intro h A B hA hB
      have hMA : M ≅[L] A := by
        rw [elementarilyEquivalent_iff]
        intro φ
        constructor
        · intro hφ
          exact Theory.realize_sentence_of_mem (L.completeTheory M) (mem_completeTheory.mpr hφ)
        · intro hφ
          by_contra hnot
          have hnot_mem : φ.not ∈ L.completeTheory M := by
            rw [mem_completeTheory]
            simpa [Sentence.Realize] using hnot
          have hAnot : A ⊨ φ.not := Theory.realize_sentence_of_mem (L.completeTheory M) hnot_mem
          exact hAnot hφ
      have hMB : M ≅[L] B := by
        rw [elementarilyEquivalent_iff]
        intro φ
        constructor
        · intro hφ
          exact Theory.realize_sentence_of_mem (L.completeTheory M) (mem_completeTheory.mpr hφ)
        · intro hφ
          by_contra hnot
          have hnot_mem : φ.not ∈ L.completeTheory M := by
            rw [mem_completeTheory]
            simpa [Sentence.Realize] using hnot
          have hBnot : B ⊨ φ.not := Theory.realize_sentence_of_mem (L.completeTheory M) hnot_mem
          exact hBnot hφ
      obtain ⟨eA⟩ := h A hA hMA
      obtain ⟨eB⟩ := h B hB hMB
      exact ⟨eB.comp eA.symm⟩
  · intro M N _ _ _ _ hM hNM hMdlo hMN
    haveI : M ⊨ Language.order.dlo := hMdlo
    have hNdlo : N ⊨ Language.order.dlo := by
      rw [Theory.model_iff_subset_completeTheory]
      exact (Theory.completeTheory.subset (T := Language.order.dlo) (M := M)).trans hMN.subset
    haveI : N ⊨ Language.order.dlo := hNdlo
    exact FirstOrder.Language.aleph0_categorical_dlo
      (Theory.ModelType.of Language.order.dlo M)
      (Theory.ModelType.of Language.order.dlo N)
      hM (hNM.trans hM)
