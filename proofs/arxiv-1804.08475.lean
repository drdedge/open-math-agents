import OMAStatements.S_arxiv_1804_08475

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_08475.main := by
  intro Γ G Y _ _ σ μ l hcompat c a hcomm
  let f (s : Γ) : Equiv.Perm Y := a s * l (c s) * μ s
  have hmove (s t : Γ) : l (c s) * μ s * a t =
      μ s * a t * (μ s)⁻¹ * (l (c s) * μ s) := by
    let g := (σ s).symm (c s)
    have hp : l (c s) * μ s = μ s * l g := by
      symm
      simpa [g] using hcompat s g
    calc
      _ = μ s * l g * a t := by rw [hp]
      _ = μ s * a t * l g := by rw [mul_assoc, ← (hcomm t g).eq, ← mul_assoc]
      _ = μ s * a t * (μ s)⁻¹ * (μ s * l g) := by group
      _ = _ := by rw [← hp]
  have hprod (s t : Γ) : f s * f t =
      a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t)) * μ (s * t) := by
    calc
      _ = a s * (l (c s) * μ s * a t) * l (c t) * μ t := by dsimp [f]; group
      _ = a s * (μ s * a t * (μ s)⁻¹) * l (c s) * (μ s * l (c t)) * μ t := by
        rw [hmove]
        group
      _ = _ := by
        rw [hcompat, map_mul μ, map_mul l]
        group
  have hdef (s t : Γ) :
      a s * (μ s * a t * (μ s)⁻¹) *
        l (c s * σ s (c t) * (c (s * t))⁻¹) * (a (s * t))⁻¹ =
      f s * f t * (f (s * t))⁻¹ := by
    rw [hprod]
    simp only [map_mul, map_inv, f]
    group
  constructor
  · rintro ⟨ν, hν⟩ s t
    change (∀ s, ν s = f s) at hν
    rw [hdef, ← hν s, ← hν t, ← hν (s * t), ← map_mul ν, mul_inv_cancel]
  · intro h
    have hm (s t : Γ) : f (s * t) = f s * f t := by
      have hh := h s t
      rw [hdef] at hh
      exact (mul_inv_eq_one.mp hh).symm
    have hOne : f 1 = 1 := by
      have he : f 1 * 1 = f 1 * f 1 := by simpa using hm 1 1
      exact (mul_left_cancel he).symm
    exact ⟨{ toFun := f, map_one' := hOne, map_mul' := hm }, fun _ => rfl⟩
