import OMAStatements.S_mo_77617

open FirstOrder FirstOrder.Language OMA.S_mo_77617
open scoped Cardinal Ordinal

private def sentence : L.Sentence :=
  BoundedFormula.ex (BoundedFormula.all (BoundedFormula.ex
    (BoundedFormula.rel (L := L) Rel.mem ![.var (.inr 1), .var (.inr 2)])))

private theorem meaning (a : Ordinal) (R : Set Ordinal) :
    Holds sentence a R ↔ ∃ _ : Set.Iio a, ∀ y : Set.Iio a, ∃ z : Set.Iio a, y < z := by
  simp only [Holds, sentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_all]
  rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77617.main) := by
  intro claim
  have h := (claim ℵ₀).2 Cardinal.isRegular_aleph0 sentence ∅ (Set.empty_subset _)
  rw [Cardinal.ord_aleph0] at h
  have infiniteModel : Holds sentence ω ∅ := by
    apply (meaning _ _).2
    refine ⟨⟨0, Ordinal.natCast_lt_omega0 0⟩, ?_⟩
    intro y
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp y.property
    refine ⟨⟨(n + 1 : ℕ), Ordinal.natCast_lt_omega0 _⟩, ?_⟩
    change y.val < ((n + 1 : ℕ) : Ordinal)
    rw [hn]
    exact_mod_cast Nat.lt_succ_self n
  obtain ⟨a, ha, model⟩ := h infiniteModel
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha
  obtain ⟨x, above⟩ := (meaning _ _).1 model
  cases n with
  | zero => simpa using x.property
  | succ n =>
    have lt : (n : Ordinal) < ((n + 1 : ℕ) : Ordinal) := by exact_mod_cast Nat.lt_succ_self n
    obtain ⟨z, hz⟩ := above ⟨n, lt⟩
    have hz' := z.property
    obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp (hz'.trans (Ordinal.natCast_lt_omega0 _))
    change (n : Ordinal) < z.val at hz
    change z.val < ((n + 1 : ℕ) : Ordinal) at hz'
    rw [hm] at hz hz'
    have : n < m := by exact_mod_cast hz
    have : m < n + 1 := by exact_mod_cast hz'
    omega
