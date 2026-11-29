import Mathlib

/-!
# The left column of the RES1 coefficient triangle

Sources: https://oeis.org/A160469 and https://oeis.org/A160468
Credit: @drdedge

The left column uses the polynomial recursion supplied by Michael Somos in A160468.
The two factors on the right use the Bernoulli formulas in A160469 and A089170.
-/

namespace OMA.S_oeis_a160469

open scoped BigOperators

/-- Polynomials in the recurrence of A160468, before removing the factorial's power of two. -/
noncomputable def resPoly : ℕ → Polynomial ℚ
  | 0 => 1
  | 1 => 1
  | n + 2 =>
      Polynomial.X * ∑ k ∈ (Finset.range (n + 2)).attach,
        Polynomial.C (Nat.choose (n + 1) k.val : ℚ) *
          resPoly k.val * resPoly (n + 1 - k.val)
termination_by m => m
decreasing_by
  · have hk := Finset.mem_range.mp k.property
    omega
  · omega

/-- The first coefficient in the row indexed by `n` in A160469, which starts at one. -/
noncomputable def leftColumn (n : ℕ) : ℚ :=
  let r := n - 1
  (resPoly (2 * r)).coeff r / (2 : ℚ) ^ padicValNat 2 (2 * r).factorial

/-- A002430, the reduced numerator of the coefficient of degree `2*n-1` in tan. -/
def tangentNumerator (n : ℕ) : ℤ :=
  (((-1 : ℚ) ^ (n - 1) * 2 ^ (2 * n) * (2 ^ (2 * n) - 1) *
    bernoulli (2 * n)) / ((2 * n).factorial : ℚ)).num

/-- A089170, indexed from zero, as the ratio of the two reduced numerators. -/
def bernoulliNumeratorRatio (j : ℕ) : ℚ :=
  let n := j + 1
  let b := (4 ^ n - 1) * bernoulli (2 * n)
  ((2 * b / (2 * (n : ℚ))).num : ℚ) / (b / ((2 * n).factorial : ℚ)).num

theorem main : ∀ n : ℕ, 1 ≤ n →
    leftColumn n = (tangentNumerator n : ℚ) * bernoulliNumeratorRatio (n - 1) := by
  sorry

end OMA.S_oeis_a160469
