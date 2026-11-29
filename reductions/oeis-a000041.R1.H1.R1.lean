import OMAReductions.R_oeis_a000041_R1

/-!
The first step bounds the partition count using an encoding with two entries per
possible part size up to the integer square root. The second step concerns the
remaining candidate prime exponents. A prime divisor of the partition number
whose multiplicity is not divisible by the candidate exponent rules it out.
Only candidates surviving the tests at primes up to the index need a strict
interval between consecutive powers.
-/

namespace OMA.R_oeis_a000041_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, OMA.S_oeis_a000041.a n ≤ (n + 2) ^ (2 * n.sqrt)

def H2 : Prop := ∀ n q : ℕ, 150 < n → q.Prime →
    q ≤ (2 * n.sqrt) * Nat.clog 2 (n + 2) →
    (∀ r : ℕ, r.Prime → r ≤ n → q ∣ (OMA.S_oeis_a000041.a n).factorization r) →
    ∃ b : ℕ, b ^ q < OMA.S_oeis_a000041.a n ∧ OMA.S_oeis_a000041.a n < (b + 1) ^ q

theorem main : H1 → H2 → OMA.R_oeis_a000041_R1.H1 := by
  intro countBound gaps n y q hn hq hy eqPower
  have exponentBound : q ≤ (2 * n.sqrt) * Nat.clog 2 (n + 2) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      2 ^ q ≤ y ^ q := Nat.pow_le_pow_left hy q
      _ = OMA.S_oeis_a000041.a n := eqPower.symm
      _ ≤ (n + 2) ^ (2 * n.sqrt) := countBound n
      _ ≤ (2 ^ Nat.clog 2 (n + 2)) ^ (2 * n.sqrt) :=
        Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _
      _ = 2 ^ ((2 * n.sqrt) * Nat.clog 2 (n + 2)) := by rw [← pow_mul, Nat.mul_comm]
  have valuations (r : ℕ) : q ∣ (OMA.S_oeis_a000041.a n).factorization r := by
    rw [eqPower, Nat.factorization_pow]
    exact ⟨y.factorization r, rfl⟩
  obtain ⟨b, lower, upper⟩ := gaps n q hn hq exponentBound (fun r _ _ => valuations r)
  rw [eqPower] at lower upper
  by_cases h : y ≤ b
  · exact (not_lt_of_ge (Nat.pow_le_pow_left h q)) lower
  · exact (not_lt_of_ge (Nat.pow_le_pow_left (by omega : b + 1 ≤ y) q)) upper

end OMA.R_oeis_a000041_R1_H1_R1
