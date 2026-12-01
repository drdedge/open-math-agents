import OMAReductions.R_Erdos477_erdos_477_variants_X_pow_three_R1

theorem OMA.solution : OMA.R_Erdos477_erdos_477_variants_X_pow_three_R1.H1 := by
  intro h2 A
  by_contra hall
  push Not at hall
  have hcov : ∀ z : ℤ, ∃ a ∈ A, ∃ k : ℤ, z = a + k ^ 3 := by
    intro z
    obtain ⟨⟨a, c⟩, ⟨⟨ha, ⟨k, rfl⟩⟩, hz⟩, _⟩ := hall z
    exact ⟨a, ha, k, by simpa using hz⟩
  have huniq : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ x y : ℤ, a - b ≠ x ^ 3 - y ^ 3 := by
    intro a ha b hb hab x y heq
    obtain ⟨p, _, hp⟩ := hall (a + y ^ 3)
    have h1 : (a, y ^ 3) = p := hp (a, y ^ 3)
      ⟨⟨ha, ⟨y, by simp⟩⟩, rfl⟩
    have h2' : (b, x ^ 3) = p := hp (b, x ^ 3)
      ⟨⟨hb, ⟨x, by simp⟩⟩, by linarith⟩
    have hpair : (a, y ^ 3) = (b, x ^ 3) := h1.trans h2'.symm
    exact hab (congrArg Prod.fst hpair)
  obtain ⟨a₀, ha₀, _, _⟩ := hcov 0
  let B : Set ℤ := {x | x + a₀ ∈ A}
  have hB0 : (0 : ℤ) ∈ B := by simpa [B] using ha₀
  have hBcov : ∀ z : ℤ, ∃ k : ℤ, z - k ^ 3 ∈ B := by
    intro z
    obtain ⟨a, ha, k, hz⟩ := hcov (z + a₀)
    refine ⟨k, ?_⟩
    show z - k ^ 3 + a₀ ∈ A
    have : z - k ^ 3 + a₀ = a := by linarith
    rwa [this]
  have hBuniq : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ∀ x y : ℤ, a - b ≠ x ^ 3 - y ^ 3 := by
    intro a ha b hb hab x y heq
    exact huniq (a + a₀) ha (b + a₀) hb (by omega) x y (by linarith)
  -- Show ∃ b ∈ B, b ≠ 0 because 2 is not an integer cube
  obtain ⟨k₂, hk₂⟩ := hBcov 2
  have hb_ne : 2 - k₂ ^ 3 ≠ 0 := by
    intro hzero
    have hkcube : k₂ ^ 3 = 2 := by linarith
    rcases le_or_gt k₂ 1 with hle | hgt
    · rcases le_or_gt k₂ 0 with hle0 | hgt0
      · have : k₂ ^ 3 ≤ 0 := by nlinarith [sq_nonneg k₂]
        linarith
      · have : k₂ = 1 := by omega
        subst this; norm_num at hkcube
    · have hge2 : 2 ≤ k₂ := by omega
      have : 8 ≤ k₂ ^ 3 := by nlinarith [sq_nonneg (k₂ - 2)]
      linarith
  rcases lt_or_gt_of_ne hb_ne with hneg | hpos
  · -- Negate B: C = {x | -x ∈ B}
    let C : Set ℤ := {x | -x ∈ B}
    refine h2 ⟨C, ?_, ⟨-(2 - k₂ ^ 3), by simpa [C] using hk₂, by linarith⟩, ?_, ?_⟩
    · show -(0 : ℤ) ∈ B; simpa using hB0
    · intro z
      obtain ⟨k, hk⟩ := hBcov (-z)
      refine ⟨-k, ?_⟩
      show -(z - (-k) ^ 3) ∈ B
      have : -(z - (-k) ^ 3) = -z - k ^ 3 := by ring
      rwa [this]
    · intro a ha b hb hab x y heq
      exact hBuniq (-a) ha (-b) hb (by omega) (-x) (-y) (by linarith [show (-x) ^ 3 = -(x ^ 3) by ring, show (-y) ^ 3 = -(y ^ 3) by ring])
  · exact h2 ⟨B, hB0, ⟨2 - k₂ ^ 3, hk₂, hpos⟩, hBcov, hBuniq⟩
