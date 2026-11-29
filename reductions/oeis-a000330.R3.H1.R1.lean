import OMAReductions.R_oeis_a000330_R3

namespace OMA.R_oeis_a000330_R3_H1_R1

open OMA.S_oeis_a000330

/-- The next 2,048 targets after the interval certified in the parent reduction. -/
def H1 : Prop := ∀ z : ℤ, 2048 < z → z ≤ 4096 →
  ∃ a b c : ℤ, z = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c

/-- Centering the triple replaces three unbounded indices by one and a finite divisor test. -/
def H2 : Prop := ∀ z : ℤ,
  (∃ a b c : ℤ, z = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) ↔
  (∃ k t : ℤ, z = generalizedPolygonalPyramidal 4 k + t^2 ∨ z = generalizedPolygonalPyramidal 4 k - t^2) ∨ ∃ s : ℤ,
    let N := generalizedPolygonalPyramidal 4 s-z
    let ds := N.natAbs.divisors.image (fun d : ℕ => (d : ℤ)) ∪
      N.natAbs.divisors.image (fun d : ℕ => -(d : ℤ))
    ∃ u ∈ ds, ∃ v ∈ ds, u*v*(2*s+1-u-v)=N

/-- Find a successful center for each remaining target outside the two shifted-square families. -/
def H3 : Prop := ∀ z : ℤ, 4096 < z →
  ¬ (∃ k t : ℤ, z = generalizedPolygonalPyramidal 4 k + t^2 ∨ z = generalizedPolygonalPyramidal 4 k - t^2) → ∃ s : ℤ,
    let N := generalizedPolygonalPyramidal 4 s-z
    let ds := N.natAbs.divisors.image (fun d : ℕ => (d : ℤ)) ∪
      N.natAbs.divisors.image (fun d : ℕ => -(d : ℤ))
    ∃ u ∈ ds, ∃ v ∈ ds, u*v*(2*s+1-u-v)=N

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000330_R3.H1 := by
  intro finite criterion tail z hz
  by_cases hu : z ≤ 4096
  · exact finite z hz hu
  apply (criterion z).mpr
  by_cases hs : ∃ k t : ℤ, z = generalizedPolygonalPyramidal 4 k + t^2 ∨ z = generalizedPolygonalPyramidal 4 k - t^2
  · exact Or.inl hs
  · exact Or.inr (tail z (by omega) hs)

end OMA.R_oeis_a000330_R3_H1_R1
