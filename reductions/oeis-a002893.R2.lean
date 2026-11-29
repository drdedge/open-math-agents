import OMAStatements.S_oeis_a002893

open Polynomial Finset OMA.S_oeis_a002893

namespace OMA.R_oeis_a002893_R2

/-- The possible rational roots have numerator -1, denominator twice an odd
number, and occur only at odd indices. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → ∀ q : ℚ, (g n).eval q = 0 →
    Odd n ∧ q.num = -1 ∧ q.den % 4 = 2

/-- Exclude the remaining possible rational roots in odd degrees. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → ∀ q : ℚ, q.num = -1 →
    q.den % 4 = 2 → (g n).eval q ≠ 0

/-- There is no factorization into two factors each of degree at least two. -/
def H3 : Prop := ∀ n : ℕ, 1 < n → ∀ A B : ℚ[X],
    2 ≤ A.natDegree → 2 ≤ B.natDegree → g n ≠ A * B

private theorem coeff_g (n k : ℕ) :
    (g n).coeff k = if k ≤ n then (((n.choose k)^2*k.centralBinom : ℕ):ℚ) else 0 := by
  simp only [g, finsetSum_coeff, coeff_C_mul_X_pow]
  simp [Nat.centralBinom]

private theorem degree_g (n : ℕ) : (g n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by simp [coeff_g, hk.not_ge]
  · simp [coeff_g, Nat.centralBinom_ne_zero]

private theorem small_factor (f h : ℚ[X]) (n : ℕ) (hf : f.natDegree ≤ 1)
    (heq : g n = f*h) (hn : 0 < n) (hx : ∀ q : ℚ, (g n).eval q ≠ 0) : IsUnit f := by
  have hne : g n ≠ 0 := by
    intro he
    have hh := degree_g n
    rw [he, natDegree_zero] at hh
    omega
  have hfne : f ≠ 0 := by rintro rfl; simp_all
  rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hfne]
  by_cases h0 : f.natDegree = 0
  · simp [h0]
  · have h1 : f.natDegree = 1 := by omega
    obtain ⟨q,hq⟩ := exists_root_of_degree_eq_one (p := f) (by rw [degree_eq_natDegree hfne,h1]; rfl)
    apply False.elim (hx q ?_)
    rw [heq, eval_mul, hq.eq_zero, zero_mul]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a002893.main := by
  intro h1 h2 h3 n hn
  by_cases ho : n = 1
  · apply irreducible_of_degree_eq_one
    have hd : (g n).natDegree = 1 := (degree_g n).trans ho
    rw [degree_eq_natDegree (fun h => by rw [h, natDegree_zero] at hd; omega), hd]
    rfl
  · have hh : 1 < n := by omega
    have hx : ∀ q : ℚ, (g n).eval q ≠ 0 := by
      intro q he
      obtain ⟨ho,ha,hb⟩ := h1 n hh q he
      exact h2 n hh ho q ha hb he
    refine ⟨not_isUnit_of_natDegree_pos _ (by rw [degree_g]; omega), ?_⟩
    intro A B he
    by_cases hA : 2 ≤ A.natDegree
    · have hB : B.natDegree ≤ 1 := by
        by_contra! hnB
        exact h3 n hh A B hA hnB he
      exact Or.inr (small_factor B A n hB (by simpa only [mul_comm] using he) hn hx)
    · exact Or.inl (small_factor A B n (by omega) he hn hx)
end OMA.R_oeis_a002893_R2
