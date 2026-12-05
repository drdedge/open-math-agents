import OMAStatements.S_mo_403044

theorem OMA.solution : type_of% @OMA.S_mo_403044.main := by
  intro V
  refine ⟨?_, ?_⟩
  · intro v hv
    obtain ⟨a, b, c⟩ := v
    have h : a + b + c = 0 := hv
    refine ⟨(a, b), ?_, ?_⟩
    · have hc : c = -a - b := by linarith
      show (a, b, c) = (a, b, -a - b)
      rw [hc]
    · rintro ⟨a', b'⟩ hab
      simp only [Prod.mk.injEq] at hab
      obtain ⟨h1, h2, _⟩ := hab
      rw [h1, h2]
  · intro v hv hne l hl
    obtain ⟨a, b, c⟩ := v
    have h : a + b + c = 0 := hv
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hl
    obtain ⟨h1, h2, h3⟩ := hl
    have hS1 : (a ^ 2 + b ^ 2 + c ^ 2) * (1 + 2 * l) = 0 := by
      linear_combination (a + b + c) * h - 2 * b * h2 - 2 * c * h3 - 2 * a * h1
    have hS2 : (a ^ 2 + b ^ 2 + c ^ 2) * (1 - l ^ 2) = 0 := by
      linear_combination (c + l * a) * h1 + (a + l * b) * h2 + (b + l * c) * h3
    have hS : a ^ 2 + b ^ 2 + c ^ 2 = 0 := by
      linear_combination (4 / 3 : ℝ) * hS2 - ((1 - 2 * l) / 3) * hS1
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    apply hne
    rw [ha, hb, hc]
    rfl
