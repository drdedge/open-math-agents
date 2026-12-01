import OMAStatements.S_mo_96347

open OMA.S_mo_96347

private lemma sum_map_mul (c : ℝ) (l : List ℝ) : (l.map (c * ·)).sum = c * l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; ring

private lemma entropy_append (l₁ l₂ : List ℝ) : entropy (l₁ ++ l₂) = entropy l₁ + entropy l₂ := by
  induction l₁ with
  | nil => simp [entropy]
  | cons x xs ih => simp [entropy, ih, add_assoc]

private lemma entropy_map_mul {c : ℝ} (hc : 0 < c) :
    ∀ l : List ℝ, (∀ x ∈ l, 0 < x) →
      entropy (l.map (c * ·)) = -c * Real.log c * l.sum + c * entropy l := by
  intro l
  induction l with
  | nil => intro _; simp [entropy]
  | cons x xs ih =>
    intro hpos
    have hx : 0 < x := hpos x (by simp)
    have hxs : ∀ y ∈ xs, 0 < y := fun y hy => hpos y (by simp [hy])
    simp only [List.map_cons, entropy, List.sum_cons, ih hxs]
    rw [Real.log_mul hc.ne' hx.ne']
    ring

private lemma weights_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ∀ n : ℕ, ∀ x ∈ weights p n, 0 < x := by
  intro n
  induction n with
  | zero =>
    intro x hx
    simp only [weights, List.mem_singleton] at hx
    linarith
  | succ n ih =>
    intro x hx
    simp only [weights, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact mul_pos (by linarith) (ih y hy)
    · exact mul_pos hp (ih y hy)

theorem OMA.solution : type_of% @OMA.S_mo_96347.main := by
  intro p hp hp' n
  induction n with
  | zero =>
    simp [weights, entropy]
  | succ n ih =>
    rcases ih with ⟨hsum, hent⟩
    have hpos := weights_pos hp hp' n
    have h1p : 0 < 1 - p := by linarith
    constructor
    · simp only [weights, List.sum_append, sum_map_mul, hsum]
      ring
    · simp only [weights, entropy_append, entropy_map_mul h1p _ hpos, entropy_map_mul hp _ hpos,
        hsum, hent, Nat.cast_add, Nat.cast_one]
      ring
