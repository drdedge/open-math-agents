import OMAReductions.R_Erdos101_erdos_101_R40

open EuclideanGeometry

private lemma exists_covector_of_line (L : AffineSubspace ℝ ℝ²)
    (hL : ∃ p q : ℝ², p ≠ q ∧ L = affineSpan ℝ ({p, q} : Set ℝ²)) :
    ∃ a b c : ℝ, 0 < a ^ 2 + b ^ 2 ∧ ∀ x : ℝ², x ∈ L ↔ a * x 0 + b * x 1 + c = 0 := by
  obtain ⟨p, q, hpq, rfl⟩ := hL
  let a : ℝ := q 1 - p 1
  let b : ℝ := -(q 0 - p 0)
  let c : ℝ := -(a * p 0 + b * p 1)
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    apply hpq
    ext i
    fin_cases i
    · change p 0 = q 0
      dsimp only [b] at h
      linarith
    · change p 1 = q 1
      dsimp only [a] at h
      linarith
  have hpos : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with ha | hb
    · have : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      nlinarith [sq_nonneg b]
    · have : 0 < b ^ 2 := sq_pos_of_ne_zero hb
      nlinarith [sq_nonneg a]
  refine ⟨a, b, c, hpos, ?_⟩
  let f : ℝ² →ᵃ[ℝ] ℝ :=
    { toFun := fun x => a * x 0 + b * x 1 + c
      linear :=
        { toFun := fun v => a * v 0 + b * v 1
          map_add' := fun u v => by simp; ring
          map_smul' := fun r v => by simp; ring }
      map_vadd' := fun v x => by simp; ring }
  have hp_zero : f p = 0 := by
    change a * p 0 + b * p 1 + c = 0
    dsimp only [c]; ring
  have hq_zero : f q = 0 := by
    change a * q 0 + b * q 1 + c = 0
    dsimp only [a, b, c]; ring
  intro x
  constructor
  · intro hx
    let H : AffineSubspace ℝ ℝ² := AffineSubspace.comap f (affineSpan ℝ ({(0 : ℝ)} : Set ℝ))
    have hsub : affineSpan ℝ ({p, q} : Set ℝ²) ≤ H := by
      refine affineSpan_le.mpr ?_
      rintro y (hy | hy)
      · rw [Set.mem_singleton_iff.mp hy]
        show f p ∈ affineSpan ℝ ({(0 : ℝ)} : Set ℝ)
        rw [hp_zero]
        exact subset_affineSpan ℝ _ (Set.mem_singleton 0)
      · rw [Set.mem_singleton_iff.mp hy]
        show f q ∈ affineSpan ℝ ({(0 : ℝ)} : Set ℝ)
        rw [hq_zero]
        exact subset_affineSpan ℝ _ (Set.mem_singleton 0)
    have hxH : f x ∈ affineSpan ℝ ({(0 : ℝ)} : Set ℝ) := hsub hx
    have hfx : f x = 0 := by simpa [AffineSubspace.mem_affineSpan_singleton] using hxH
    exact hfx
  · intro hx
    have hp_mem : p ∈ affineSpan ℝ ({p, q} : Set ℝ²) :=
      subset_affineSpan ℝ _ (by simp)
    have hq_mem : q ∈ affineSpan ℝ ({p, q} : Set ℝ²) :=
      subset_affineSpan ℝ _ (by simp)
    have hrel : (q 1 - p 1) * (x 0 - p 0) = (q 0 - p 0) * (x 1 - p 1) := by
      dsimp only [a, b, c] at hx
      linarith
    rcases hab with ha | hb
    · have hdy : q 1 - p 1 ≠ 0 := ha
      let t : ℝ := (x 1 - p 1) / (q 1 - p 1)
      have hx_eq : x = AffineMap.lineMap p q t := by
        ext i
        fin_cases i
        · change x 0 = (AffineMap.lineMap p q t) 0
          simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
            PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, t]
          field_simp [hdy]
          linarith
        · change x 1 = (AffineMap.lineMap p q t) 1
          simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
            PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, t]
          field_simp [hdy]
          ring
      rw [hx_eq]
      exact AffineMap.lineMap_mem t hp_mem hq_mem
    · have hdx : q 0 - p 0 ≠ 0 := neg_ne_zero.mp hb
      let t : ℝ := (x 0 - p 0) / (q 0 - p 0)
      have hx_eq : x = AffineMap.lineMap p q t := by
        ext i
        fin_cases i
        · change x 0 = (AffineMap.lineMap p q t) 0
          simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
            PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, t]
          field_simp [hdx]
          ring
        · change x 1 = (AffineMap.lineMap p q t) 1
          simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
            PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, t]
          field_simp [hdx]
          linarith
      rw [hx_eq]
      exact AffineMap.lineMap_mem t hp_mem hq_mem

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R40.H1 := by
  classical
  intro S B hB
  have hcov : ∀ L : AffineSubspace ℝ ℝ²,
      ∃ abc : ℝ × ℝ × ℝ,
        L ∈ B →
          0 < abc.1 ^ 2 + abc.2.1 ^ 2 ∧
          ∀ p : ℝ², p ∈ L ↔ abc.1 * p 0 + abc.2.1 * p 1 + abc.2.2 = 0 := by
    intro L
    by_cases hLB : L ∈ B
    · have hmem := hB L hLB
      obtain ⟨⟨p, hp, q, hq, hpq, hL_eq⟩, _⟩ := hmem
      obtain ⟨a, b, c, hpos, hiff⟩ := exists_covector_of_line L ⟨p, q, hpq, hL_eq.symm⟩
      exact ⟨(a, b, c), fun _ => ⟨hpos, hiff⟩⟩
    · exact ⟨(0, 0, 0), fun h => (hLB h).elim⟩
  let aL : AffineSubspace ℝ ℝ² → ℝ := fun L => (Classical.choose (hcov L)).1
  let bL : AffineSubspace ℝ ℝ² → ℝ := fun L => (Classical.choose (hcov L)).2.1
  let cL : AffineSubspace ℝ ℝ² → ℝ := fun L => (Classical.choose (hcov L)).2.2
  have hspec : ∀ L ∈ B,
      0 < (aL L) ^ 2 + (bL L) ^ 2 ∧
      ∀ p : ℝ², p ∈ L ↔ aL L * p 0 + bL L * p 1 + cL L = 0 :=
    fun L hL => Classical.choose_spec (hcov L) hL
  refine ⟨aL, bL, cL, hspec, ?_, ?_⟩
  · intro L₁ hL₁ L₂ hL₂ hne hdet p ⟨hp₁, hp₂⟩
    apply hne
    have h1 := (hspec L₁ hL₁).2
    have h2 := (hspec L₂ hL₂).2
    have hpos1 := (hspec L₁ hL₁).1
    have hpos2 := (hspec L₂ hL₂).1
    have hp1_eq : aL L₁ * p 0 + bL L₁ * p 1 + cL L₁ = 0 := (h1 p).mp hp₁
    have hp2_eq : aL L₂ * p 0 + bL L₂ * p 1 + cL L₂ = 0 := (h2 p).mp hp₂
    have hab1 : aL L₁ ≠ 0 ∨ bL L₁ ≠ 0 := by
      by_contra h; push Not at h; nlinarith
    have hab2 : aL L₂ ≠ 0 ∨ bL L₂ ≠ 0 := by
      by_contra h; push Not at h; nlinarith
    ext q
    rw [h1 q, h2 q]
    have hrelA : aL L₁ * (aL L₂ * q 0 + bL L₂ * q 1 + cL L₂) =
        aL L₂ * (aL L₁ * q 0 + bL L₁ * q 1 + cL L₁) := by
      linear_combination aL L₁ * hp2_eq - aL L₂ * hp1_eq + (q 1 - p 1) * hdet
    have hrelB : bL L₁ * (aL L₂ * q 0 + bL L₂ * q 1 + cL L₂) =
        bL L₂ * (aL L₁ * q 0 + bL L₁ * q 1 + cL L₁) := by
      linear_combination bL L₁ * hp2_eq - bL L₂ * hp1_eq + (p 0 - q 0) * hdet
    constructor
    · intro hq1
      rw [hq1, mul_zero] at hrelA hrelB
      rcases hab1 with ha1 | hb1
      · exact (mul_eq_zero.mp hrelA).resolve_left ha1
      · exact (mul_eq_zero.mp hrelB).resolve_left hb1
    · intro hq2
      rw [hq2, mul_zero] at hrelA hrelB
      rcases hab2 with ha2 | hb2
      · exact (mul_eq_zero.mp hrelA.symm).resolve_left ha2
      · exact (mul_eq_zero.mp hrelB.symm).resolve_left hb2
  · intro L₁ hL₁ L₂ hL₂ hdet
    let Δ : ℝ := aL L₁ * bL L₂ - aL L₂ * bL L₁
    have hΔ : Δ ≠ 0 := hdet
    let p : ℝ² := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      ![(bL L₁ * cL L₂ - bL L₂ * cL L₁) / Δ, (cL L₁ * aL L₂ - cL L₂ * aL L₁) / Δ]
    have hp0 : p 0 = (bL L₁ * cL L₂ - bL L₂ * cL L₁) / Δ := rfl
    have hp1 : p 1 = (cL L₁ * aL L₂ - cL L₂ * aL L₁) / Δ := rfl
    have hpL1 : p ∈ L₁ := by
      rw [(hspec L₁ hL₁).2 p, hp0, hp1]
      field_simp [hΔ]
      dsimp only [Δ]
      ring
    have hpL2 : p ∈ L₂ := by
      rw [(hspec L₂ hL₂).2 p, hp0, hp1]
      field_simp [hΔ]
      dsimp only [Δ]
      ring
    refine ⟨p, hpL1, hpL2, ?_, ?_, ?_, ?_⟩
    · intro q hq1 hq2
      have hq1' := ((hspec L₁ hL₁).2 q).mp hq1
      have hq2' := ((hspec L₂ hL₂).2 q).mp hq2
      have hΔq0 : Δ * q 0 = bL L₁ * cL L₂ - bL L₂ * cL L₁ := by
        dsimp only [Δ]; linear_combination bL L₂ * hq1' - bL L₁ * hq2'
      have hΔq1 : Δ * q 1 = cL L₁ * aL L₂ - cL L₂ * aL L₁ := by
        dsimp only [Δ]; linear_combination -aL L₂ * hq1' + aL L₁ * hq2'
      ext i
      fin_cases i
      · change q 0 = p 0
        rw [hp0]; exact (eq_div_iff hΔ).mpr (by linarith)
      · change q 1 = p 1
        rw [hp1]; exact (eq_div_iff hΔ).mpr (by linarith)
    · rw [hp0]; exact mul_div_cancel₀ _ hΔ
    · rw [hp1]; exact mul_div_cancel₀ _ hΔ
    · intro L₃ hL₃
      rw [(hspec L₃ hL₃).2 p, hp0, hp1]
      have hmul : Δ * (aL L₃ * ((bL L₁ * cL L₂ - bL L₂ * cL L₁) / Δ) +
          bL L₃ * ((cL L₁ * aL L₂ - cL L₂ * aL L₁) / Δ) + cL L₃) =
          aL L₁ * (bL L₂ * cL L₃ - bL L₃ * cL L₂) -
            bL L₁ * (aL L₂ * cL L₃ - aL L₃ * cL L₂) +
            cL L₁ * (aL L₂ * bL L₃ - aL L₃ * bL L₂) := by
        field_simp [hΔ]
        dsimp only [Δ]
        ring
      rw [← hmul]
      exact ⟨fun h => by rw [h, mul_zero], fun h => (mul_eq_zero.mp h).resolve_left hΔ⟩
