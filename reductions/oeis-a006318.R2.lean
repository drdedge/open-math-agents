import OMAStatements.S_oeis_a006318
import Mathlib.FieldTheory.Finite.Extension

-- Reduction of Sun's small-prime conjecture for large Schröder numbers.
-- Credit: @drdedge
-- Thanks to @Alewawa for the coefficient and degree lemmas in the first reduction.

open Finset Polynomial OMA.S_oeis_a006318

namespace OMA.R_oeis_a006318_R2

/-- Verify the initial range, including degree ten where the prime bound is tight. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 10 →
    ∃ p : ℕ, p.Prime ∧ p < n * (n+1) ∧ Irreducible (schroderPoly p n)

/-- Berlekamp's criterion. Squarefree reducible polynomials have a nonconstant
Frobenius-fixed CRT idempotent in the quotient algebra. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]), 0 < f.natDegree → Squarefree f →
    Module.finrank (ZMod p) (AlgHom.equalizer
      (FiniteField.frobeniusAlgHom (ZMod p) (AdjoinRoot f)) (AlgHom.id _ _)) = 1 →
    Irreducible f

/-- Obtain a small prime with squarefree reduction and nullity one for
Frobenius minus identity. In the power basis the Frobenius columns are the
remainders of X^(pj) for j from zero to n-1. -/
def H3 : Prop :=
  ∀ n : ℕ, 10 < n → ∃ p : ℕ, ∃ hp : p.Prime, p < n * (n+1) ∧
    letI : Fact p.Prime := ⟨hp⟩
    let f := schroderPoly p n
    Squarefree f ∧ Module.finrank (ZMod p) (AlgHom.equalizer
      (FiniteField.frobeniusAlgHom (ZMod p) (AdjoinRoot f)) (AlgHom.id _ _)) = 1

private theorem schroder_degree (p n : ℕ) [Fact p.Prime] :
    (schroderPoly p n).natDegree = n := by
  unfold schroderPoly
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_sum_le_of_forall_le
    intro k _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  · rw [finsetSum_coeff, Finset.sum_eq_single 0]
    · simp [schroder]
    · intro k hk hne
      have hkn : k < n + 1 := mem_range.mp hk
      have h : n ≠ n - k := by omega
      simp [h]
    · simp

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a006318.main := by
  intro small criterion tail n hn
  by_cases h : n ≤ 10
  · exact small n hn h
  · obtain ⟨p,hp,hb,hs,hr⟩ := tail n (by omega)
    let : Fact p.Prime := ⟨hp⟩
    refine ⟨p,hp,hb,criterion p (schroderPoly p n) ?_ hs hr⟩
    rw [schroder_degree]
    omega

/-- In an irreducible quotient the Frobenius-fixed elements are exactly the prime
field. Thus the rank test imposes no extra arithmetic assumption on the tail. -/
theorem fixedRankOfIrr {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) (hi : Irreducible f) :
    Module.finrank (ZMod p) (AlgHom.equalizer
      (FiniteField.frobeniusAlgHom (ZMod p) (AdjoinRoot f)) (AlgHom.id _ _)) = 1 := by
  let : Fact (Irreducible f) := ⟨hi⟩
  have : CharP (AdjoinRoot f) p := charP_of_injective_algebraMap' (ZMod p) p
  rw [Subalgebra.finrank_eq_one_iff,eq_bot_iff]
  intro x hx
  have hp : x^p = x := by
    simpa [FiniteField.coe_frobeniusAlgHom] using (AlgHom.mem_equalizer _ _ _).mp hx
  obtain ⟨z,hz⟩ := (mem_bot_iff_intCast p (AdjoinRoot f)).mp
      ((Subfield.mem_bot_iff_pow_eq_self (AdjoinRoot f) p).mpr hp)
  exact ⟨(z : ZMod p), by simpa using hz⟩

theorem tail_of_solution (sol : type_of% @OMA.S_oeis_a006318.main) : H3 := by
  intro n hn
  obtain ⟨p,hp,hb,hi⟩ := sol n (by omega)
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨p,hp,hb,hi.squarefree,fixedRankOfIrr _ hi⟩

end OMA.R_oeis_a006318_R2
