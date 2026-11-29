import OMAStatements.S_oeis_a005097

open OMA.S_oeis_a005097
namespace OMA.R_oeis_a005097_R1

/-- Up to the first failure of the indicated small-summand bound, every
target has a representation whose smaller odd prime is at most 359. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n < 97234 →
    ∃ a b : ℕ, a ≤ 179 ∧ inA005097 a ∧ inA005097 b ∧ a+b=n

/-- After diagonal and small-prime representations have been exhausted,
find two distinct large summands. -/
def H2 : Prop := ∀ n : ℕ, 97234 ≤ n → ¬ (n+1).Prime →
    (∀ a : ℕ, a ≤ 179 → inA005097 a → ¬ (2*(n-a)+1).Prime) →
    ∃ a b : ℕ, 179 < a ∧ a < b ∧ inA005097 a ∧ inA005097 b ∧ a+b=n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005097.main := by
  intro h1 h2 n hn
  by_cases hsmall : n < 97234
  · obtain ⟨a,b,_,ha,hb,he⟩ := h1 n hn hsmall
    exact ⟨a,b,ha,hb,he⟩
  by_cases hprime : (n+1).Prime
  · obtain ⟨j,hj⟩ := hprime.odd_of_ne_two (by omega)
    have hm : inA005097 j := ⟨by omega, by convert hprime using 1 <;> omega⟩
    exact ⟨j,j,hm,hm,by omega⟩
  by_cases h : ∃ a : ℕ, a ≤ 179 ∧ inA005097 a ∧ (2*(n-a)+1).Prime
  · obtain ⟨a,ha,hA,hB⟩ := h
    exact ⟨a,n-a,hA,⟨by omega,hB⟩,by omega⟩
  · obtain ⟨a,b,_,_,ha,hb,he⟩ := h2 n (by omega) hprime
      (fun a ha hA hB => h ⟨a,ha,hA,hB⟩)
    exact ⟨a,b,ha,hb,he⟩
end OMA.R_oeis_a005097_R1
