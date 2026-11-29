import OMAStatements.S_oeis_a005117
import Mathlib.Tactic.IntervalCases
/-!
The bounded-prime clause supplies a prime evaluation outside the root disk, hence
irreducibility. The remaining infinitude is a Bunyakovsky-type assertion restricted
to irreducible squarefree-digit polynomials without a fixed prime divisor.
The length-two proof and the initial six bounds follow reduction R1.
-/
namespace OMA.R_oeis_a005117_R2
open scoped Polynomial
open OMA.S_oeis_a005117
private theorem nthC (i x : ℕ) (h : Nat.count (fun m : ℕ => 0 < m ∧ Squarefree m) x = i)
    (hx : 0 < x ∧ Squarefree x) : OMA.S_oeis_a005117.coeff i = x := by
  rw [← h]
  exact Nat.nth_count hx

private theorem coefficientZero : OMA.S_oeis_a005117.coeff 0 = 1 := nthC _ _ (by decide +kernel) (by decide +kernel)

private theorem coefficient1 : OMA.S_oeis_a005117.coeff 1 = 2 := nthC _ _ (by decide +kernel) (by decide +kernel)

private theorem coefficient2 : OMA.S_oeis_a005117.coeff 2 = 3 := nthC _ _ (by decide +kernel) (by decide +kernel)

private theorem coefficient3 : OMA.S_oeis_a005117.coeff 3 = 5 := nthC _ _ (by decide +kernel) (by decide +kernel)

private theorem coefficient4 : OMA.S_oeis_a005117.coeff 4 = 6 := nthC _ _ (by decide +kernel) (by decide +kernel)

private theorem coefficient5 : OMA.S_oeis_a005117.coeff 5 = 7 := nthC _ _ (by decide +kernel) (by decide +kernel)

private theorem basesTwo (b : ℕ) : b ∈ primeBases 2 ↔ 2 < b ∧ (1+2*b).Prime := by
  change (coeff (2-1) < b ∧ (∑ i ∈ Finset.range 2, coeff i*b^i).Prime) ↔ _
  simp [Finset.sum_range_succ, coefficientZero, coefficient1]

private theorem infiniteTwo : (primeBases 2).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro m
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (2*m+7)
  have hodd := Nat.odd_iff.mp (hprime.odd_of_ne_two (by omega))
  refine ⟨p/2, (basesTwo _).mpr ⟨by omega, ?_⟩, by omega⟩
  rwa [show 1+2*(p/2)=p by omega]

private theorem smallBound (n : ℕ) (hn : 2 ≤ n) (hu : n ≤ 6) :
    ∃ b ∈ primeBases n, b ≤ (n+3)*(n+4) := by
  interval_cases n
  · refine ⟨3, ?_, by decide⟩
    change coeff (2-1) < 3 ∧ (∑ i ∈ Finset.range 2, coeff i*3^i).Prime
    norm_num [Finset.sum_range_succ, coefficientZero, coefficient1]
  · refine ⟨12, ?_, by decide⟩
    change coeff (3-1) < 12 ∧ (∑ i ∈ Finset.range 3, coeff i*12^i).Prime
    norm_num [Finset.sum_range_succ, coefficientZero, coefficient1, coefficient2]
  · refine ⟨6, ?_, by decide⟩
    change coeff (4-1) < 6 ∧ (∑ i ∈ Finset.range 4, coeff i*6^i).Prime
    norm_num [Finset.sum_range_succ, coefficientZero, coefficient1, coefficient2, coefficient3]
  · refine ⟨15, ?_, by decide⟩
    change coeff (5-1) < 15 ∧ (∑ i ∈ Finset.range 5, coeff i*15^i).Prime
    norm_num [Finset.sum_range_succ, coefficientZero, coefficient1, coefficient2, coefficient3, coefficient4]
  · refine ⟨8, ?_, by decide⟩
    change coeff (6-1) < 8 ∧ (∑ i ∈ Finset.range 6, coeff i*8^i).Prime
    norm_num [Finset.sum_range_succ, coefficientZero, coefficient1, coefficient2, coefficient3, coefficient4, coefficient5]

def H1 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ b ∈ primeBases n, Irreducible (∑ i ∈ Finset.range n, Polynomial.monomial i (OMA.S_oeis_a005117.coeff i : ℤ))

def H2 : Prop := ∀ n : ℕ, 3 ≤ n → Irreducible (∑ i ∈ Finset.range n, Polynomial.monomial i (OMA.S_oeis_a005117.coeff i : ℤ)) →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ¬ (p : ℤ) ∣ (∑ i ∈ Finset.range n, Polynomial.monomial i (OMA.S_oeis_a005117.coeff i : ℤ)).eval t) →
    (primeBases n).Infinite

def H3 : Prop := ∀ n : ℕ, 13 ≤ n → ∃ b ∈ primeBases n, b ≤ (n+3)*(n+4)

def H4 : Prop := ∀ n : ℕ, 7 ≤ n → n ≤ 12 → ∃ b ∈ primeBases n, b ≤ (n+3)*(n+4)

private theorem noFixed (n : ℕ) (hn : 0 < n) (p : ℕ) (hp : p.Prime) :
    ∃ t : ℕ, ¬ (p : ℤ) ∣ (∑ i ∈ Finset.range n, Polynomial.monomial i (OMA.S_oeis_a005117.coeff i : ℤ)).eval t := by
  refine ⟨0, ?_⟩
  have hz : (∑ i ∈ Finset.range n, Polynomial.monomial i (OMA.S_oeis_a005117.coeff i : ℤ)).eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.finsetSum_coeff]
    simp [Polynomial.coeff_monomial, coefficientZero, hn]
  rw [Nat.cast_zero,hz]
  exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a005117.main := by
  intro hi hq hb hmid n hn
  have hw : ∃ b ∈ primeBases n, b ≤ (n+3)*(n+4) := by
    by_cases h : n ≤ 6
    · exact smallBound n hn h
    · by_cases h12 : n ≤ 12
      · exact hmid n (by omega) h12
      · exact hb n (by omega)
  refine ⟨?_,hw⟩
  by_cases h : n = 2
  · simpa [h] using infiniteTwo
  obtain ⟨b,hb',_⟩ := hw
  exact hq n (by omega) (hi n (by omega) b hb') (noFixed n (by omega))

end OMA.R_oeis_a005117_R2
