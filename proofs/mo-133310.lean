import OMAStatements.S_mo_133310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_133310.main := by
  intro p hp A r
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  constructor
  · rintro ⟨B, C, hB2, hC2, hdist⟩
    have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨c₀, hc₀⟩ := hCne
    let B' : Finset (ZMod p) := B.image (· + c₀)
    let C' : Finset (ZMod p) := C.image (· - c₀)
    have hsums_eq : OMA.S_mo_133310.sums B' C' = OMA.S_mo_133310.sums B C := by
      ext x
      simp only [OMA.S_mo_133310.sums, B', C', Finset.mem_image, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨_, _, ⟨⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩⟩, rfl⟩
        exact ⟨b, c, ⟨hb, hc⟩, by ring⟩
      · rintro ⟨b, c, ⟨hb, hc⟩, rfl⟩
        exact ⟨b + c₀, c - c₀, ⟨⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩⟩, by ring⟩
    have hB'card : B'.card = B.card :=
      Finset.card_image_of_injective B (add_left_injective c₀)
    have hC'card : C'.card = C.card :=
      Finset.card_image_of_injective C (fun a b h => by linear_combination h)
    let E : Finset (ZMod p) := OMA.S_mo_133310.sums B C \ A
    have hE_pow : E ∈ (Finset.univ \ A).powerset := by
      rw [Finset.mem_powerset]
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨Finset.mem_univ x, hx.2⟩
    have hS_sub : OMA.S_mo_133310.sums B C ⊆ A ∪ E := by
      intro x hx
      by_cases hxA : x ∈ A
      · exact Finset.mem_union_left E hxA
      · exact Finset.mem_union_right A (Finset.mem_sdiff.mpr ⟨hx, hxA⟩)
    have hB'_sub : B' ⊆ A ∪ E := by
      intro b' hb'
      apply hS_sub
      rw [← hsums_eq]
      simp only [OMA.S_mo_133310.sums, Finset.mem_image, Finset.mem_product, Prod.exists]
      refine ⟨b', 0, ⟨hb', ?_⟩, add_zero b'⟩
      exact Finset.mem_image.mpr ⟨c₀, hc₀, sub_self c₀⟩
    have hC'_sub : C' ⊆ OMA.S_mo_133310.centers B' (A ∪ E) := by
      intro c' hc'
      rw [OMA.S_mo_133310.centers, Finset.mem_filter]
      refine ⟨Finset.mem_univ c', fun b' hb' => hS_sub ?_⟩
      rw [← hsums_eq]
      exact Finset.mem_image.mpr ⟨(b', c'), Finset.mem_product.mpr ⟨hb', hc'⟩, rfl⟩
    have hsums_mono : OMA.S_mo_133310.sums B C ⊆
        OMA.S_mo_133310.sums B' (OMA.S_mo_133310.centers B' (A ∪ E)) := by
      rw [← hsums_eq]
      intro x hx
      simp only [OMA.S_mo_133310.sums, Finset.mem_image, Finset.mem_product, Prod.exists] at hx ⊢
      rcases hx with ⟨b', c', ⟨hb', hc'⟩, rfl⟩
      exact ⟨b', c', ⟨hb', hC'_sub hc'⟩, rfl⟩
    have hsdiff_le : (A \ OMA.S_mo_133310.sums B' (OMA.S_mo_133310.centers B' (A ∪ E))).card ≤
        (A \ OMA.S_mo_133310.sums B C).card :=
      Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl hsums_mono)
    have hC_ge : 2 ≤ (OMA.S_mo_133310.centers B' (A ∪ E)).card :=
      le_trans (by omega : 2 ≤ C'.card) (Finset.card_le_card hC'_sub)
    unfold OMA.S_mo_133310.distance at hdist
    have hEcard : E.card = (OMA.S_mo_133310.sums B C \ A).card := rfl
    refine ⟨E, hE_pow, by omega, B', Finset.mem_powerset.mpr hB'_sub, by omega, hC_ge, by omega⟩
  · rintro ⟨E, _, _, B, _, hB2, hC2, hle⟩
    let C := OMA.S_mo_133310.centers B (A ∪ E)
    refine ⟨B, C, hB2, hC2, ?_⟩
    have hsub : OMA.S_mo_133310.sums B C ⊆ A ∪ E := by
      intro x hx
      simp only [OMA.S_mo_133310.sums, Finset.mem_image, Finset.mem_product, Prod.exists] at hx
      rcases hx with ⟨b, c, ⟨hb, hc⟩, rfl⟩
      exact (Finset.mem_filter.mp hc).2 b hb
    have hsdiff : OMA.S_mo_133310.sums B C \ A ⊆ E := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rcases Finset.mem_union.mp (hsub hx.1) with hxA | hxE
      · exact False.elim (hx.2 hxA)
      · exact hxE
    have hcard_le : (OMA.S_mo_133310.sums B C \ A).card ≤ E.card := Finset.card_le_card hsdiff
    have hA_eq : (A \ OMA.S_mo_133310.sums B C).card =
        (A \ OMA.S_mo_133310.sums B (OMA.S_mo_133310.centers B (A ∪ E))).card := rfl
    unfold OMA.S_mo_133310.distance
    omega
