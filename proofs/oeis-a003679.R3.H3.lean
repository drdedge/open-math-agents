import OMAReductions.R_oeis_a003679_R3
/- See the merged A267534 proof for the three-square descent. -/
namespace ThreeSquares

/-- Squares of integers are 0, 1 or 4 modulo 8. -/
theorem sq_mod_eight (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
      x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

/-- The square of an integer is 0 mod 4 if the integer is even and 1 mod 4 otherwise. -/
theorem sq_mod_four (x : ℤ) : (x % 2 = 0 ∧ x ^ 2 % 4 = 0) ∨ (x % 2 = 1 ∧ x ^ 2 % 4 = 1) := by
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h with h | h | h | h
  · left; refine ⟨by omega, ?_⟩; simp [pow_two, Int.mul_emod, h]
  · right; refine ⟨by omega, ?_⟩; simp [pow_two, Int.mul_emod, h]
  · left; refine ⟨by omega, ?_⟩; simp [pow_two, Int.mul_emod, h]
  · right; refine ⟨by omega, ?_⟩; simp [pow_two, Int.mul_emod, h]

/-- If a sum of three squares is divisible by 4 then all three numbers are even. -/
theorem even_of_sum_three_sq_mod_four (x y z : ℤ) (h : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 0) :
    x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0 := by
  rcases sq_mod_four x with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
  rcases sq_mod_four y with ⟨hy, hy'⟩ | ⟨hy, hy'⟩ <;>
  rcases sq_mod_four z with ⟨hz, hz'⟩ | ⟨hz, hz'⟩ <;>
  omega

theorem not_sum_three_sq_of_form (a b : ℕ) (x y z : ℤ) :
    x ^ 2 + y ^ 2 + z ^ 2 ≠ ((4 ^ a * (8 * b + 7) : ℕ) : ℤ) := by
  induction a generalizing x y z with
  | zero =>
    intro h
    push_cast at h
    rcases sq_mod_eight x with hx | hx | hx <;>
    rcases sq_mod_eight y with hy | hy | hy <;>
    rcases sq_mod_eight z with hz | hz | hz <;>
    omega
  | succ a ih =>
    intro h
    have h4 : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 0 := by
      rw [h]; push_cast
      have : (4 : ℤ) ^ (a + 1) * (8 * (b : ℤ) + 7) = 4 * (4 ^ a * (8 * (b : ℤ) + 7)) := by ring
      rw [this]; omega
    obtain ⟨hx, hy, hz⟩ := even_of_sum_three_sq_mod_four x y z h4
    obtain ⟨x', rfl⟩ : ∃ x', x = 2 * x' := ⟨x / 2, by omega⟩
    obtain ⟨y', rfl⟩ : ∃ y', y = 2 * y' := ⟨y / 2, by omega⟩
    obtain ⟨z', rfl⟩ : ∃ z', z = 2 * z' := ⟨z / 2, by omega⟩
    apply ih x' y' z'
    push_cast at h ⊢
    have h' : (4 : ℤ) ^ (a + 1) * (8 * (b : ℤ) + 7) = 4 * (4 ^ a * (8 * (b : ℤ) + 7)) := by ring
    rw [h'] at h
    linarith

theorem sum_three_sq_four_mul (n : ℤ) :
    (∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n) → ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = 4 * n := by
  rintro ⟨x, y, z, rfl⟩
  exact ⟨2 * x, 2 * y, 2 * z, by ring⟩

theorem exists_form_decomp (n : ℕ) (hn : 0 < n) : ∃ a m : ℕ, n = 4 ^ a * m ∧ m % 4 ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n % 4 = 0
    · obtain ⟨a, m, hk, hm⟩ := ih (n / 4) (by omega) (by omega)
      refine ⟨a + 1, m, ?_, hm⟩
      rw [pow_succ, mul_assoc, mul_comm 4 m, ← mul_assoc, ← hk]
      omega
    · exact ⟨0, n, by simp, h⟩

end ThreeSquares

/-! ## B_Forms -/

namespace ThreeSquares

/-! Binary forms A x^2 + 2 B x y + C y^2 and their reduction. -/

/-- Value of the binary form at the vector (p, r). -/
def bA (A B C p r : ℤ) : ℤ := A * p ^ 2 + 2 * B * p * r + C * r ^ 2

/-- Value of the associated bilinear form at (p, r), (q, s). -/
def bB (A B C p q r s : ℤ) : ℤ := A * p * q + B * (p * s + q * r) + C * r * s

/-- The binary form is properly equivalent to a reduced one. -/
def BRed (A B C : ℤ) : Prop :=
  ∃ p q r s : ℤ, p * s - q * r = 1 ∧ 0 < bA A B C p r ∧
    -bA A B C p r ≤ 2 * bB A B C p q r s ∧
    2 * bB A B C p q r s ≤ bA A B C p r ∧ bA A B C p r ≤ bA A B C q s

theorem BRed.comp {A B C A1 B1 C1 : ℤ} (p q r s : ℤ) (hd : p * s - q * r = 1)
    (hA : A1 = bA A B C p r) (hB : B1 = bB A B C p q r s) (hC : C1 = bA A B C q s)
    (h : BRed A1 B1 C1) : BRed A B C := by
  obtain ⟨p', q', r', s', hd', h1, h2, h3, h4⟩ := h
  have eA : bA A1 B1 C1 p' r' = bA A B C (p * p' + q * r') (r * p' + s * r') := by
    subst hA hB hC; simp only [bA, bB]; ring
  have eB : bB A1 B1 C1 p' q' r' s' =
      bB A B C (p * p' + q * r') (p * q' + q * s') (r * p' + s * r') (r * q' + s * s') := by
    subst hA hB hC; simp only [bA, bB]; ring
  have eC : bA A1 B1 C1 q' s' = bA A B C (p * q' + q * s') (r * q' + s * s') := by
    subst hA hB hC; simp only [bA, bB]; ring
  rw [eA] at h1 h2 h3 h4
  rw [eB] at h2 h3
  rw [eC] at h4
  refine ⟨_, _, _, _, ?_, h1, h2, h3, h4⟩
  have e : (p * p' + q * r') * (r * q' + s * s') - (p * q' + q * s') * (r * p' + s * r') =
      (p * s - q * r) * (p' * s' - q' * r') := by ring
  rw [e, hd, hd']; norm_num

theorem round_exists (a b : ℤ) (ha : 0 < a) :
    ∃ k : ℤ, -a ≤ 2 * (b - k * a) ∧ 2 * (b - k * a) ≤ a := by
  have h1 := Int.emod_nonneg (2 * b + a) (show 2 * a ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos (2 * b + a) (show 0 < 2 * a by omega)
  have h3 := Int.emod_add_mul_ediv (2 * b + a) (2 * a)
  refine ⟨(2 * b + a) / (2 * a), ?_, ?_⟩ <;> nlinarith

theorem bred : ∀ n : ℕ, ∀ A B C : ℤ, A ≤ n → 0 < A → 0 < A * C - B ^ 2 → BRed A B C := by
  intro n
  induction n with
  | zero =>
    intro A B C h1 h2 _
    exfalso
    omega
  | succ n ih =>
    intro A B C hn hA hD
    obtain ⟨k, hk1, hk2⟩ := round_exists A B hA
    obtain ⟨B1, hB1⟩ : ∃ B1, B1 = B - k * A := ⟨_, rfl⟩
    obtain ⟨C1, hC1⟩ : ∃ C1, C1 = A * k ^ 2 - 2 * B * k + C := ⟨_, rfl⟩
    rw [← hB1] at hk1 hk2
    have hD1 : A * C1 - B1 ^ 2 = A * C - B ^ 2 := by subst hB1 hC1; ring
    have key : BRed A B1 C1 := by
      by_cases hc : A ≤ C1
      · have e1 : bA A B1 C1 1 0 = A := by simp only [bA]; ring
        have e2 : bB A B1 C1 1 0 0 1 = B1 := by simp only [bB]; ring
        have e3 : bA A B1 C1 0 1 = C1 := by simp only [bA]; ring
        refine ⟨1, 0, 0, 1, by ring, ?_, ?_, ?_, ?_⟩
        · rw [e1]; exact hA
        · rw [e1, e2]; exact hk1
        · rw [e1, e2]; exact hk2
        · rw [e1, e3]; exact hc
      · have hC1pos : 0 < C1 := by
          by_contra h
          rw [not_lt] at h
          nlinarith [mul_nonneg hA.le (neg_nonneg.mpr h), sq_nonneg B1]
        have hD2 : 0 < C1 * A - (-B1) ^ 2 := by
          have : C1 * A - (-B1) ^ 2 = A * C1 - B1 ^ 2 := by ring
          linarith
        have h := ih C1 (-B1) A (by omega) hC1pos hD2
        refine BRed.comp 0 (-1) 1 0 (by ring) ?_ ?_ ?_ h <;> simp only [bA, bB] <;> ring
    refine BRed.comp 1 (-k) 0 1 (by ring) ?_ ?_ ?_ key
    · simp only [bA]; ring
    · simp only [bB]; rw [hB1]; ring
    · simp only [bA]; rw [hC1]; ring

theorem bred_bound (A B C : ℤ) (hA : 0 < A) (hD : 0 < A * C - B ^ 2) :
    ∃ p q r s : ℤ, p * s - q * r = 1 ∧ 0 < bA A B C p r ∧
      -bA A B C p r ≤ 2 * bB A B C p q r s ∧
      2 * bB A B C p q r s ≤ bA A B C p r ∧ bA A B C p r ≤ bA A B C q s ∧
      bA A B C p r * bA A B C q s - bB A B C p q r s ^ 2 = A * C - B ^ 2 := by
  obtain ⟨p, q, r, s, hd, h⟩ := bred A.toNat A B C (Int.self_le_toNat A) hA hD
  refine ⟨p, q, r, s, hd, h.1, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
  have e : bA A B C p r * bA A B C q s - bB A B C p q r s ^ 2 =
      (A * C - B ^ 2) * (p * s - q * r) ^ 2 := by simp only [bA, bB]; ring
  rw [e, hd]; ring

theorem aux_bound (A B C D : ℤ) (hpos : 0 < A) (hl : -A ≤ 2 * B) (hu : 2 * B ≤ A)
    (hle : A ≤ C) (hdet : A * C - B ^ 2 = D) : 3 * A ^ 2 ≤ 4 * D := by
  have e1 : 0 ≤ (A - 2 * B) * (A + 2 * B) := mul_nonneg (by linarith) (by linarith)
  have e2 : A * A ≤ A * C := mul_le_mul_of_nonneg_left hle hpos.le
  nlinarith

theorem aux_lt (a c22 c12 A : ℤ) (hge : 2 ≤ a) (hminor : c22 * a - c12 ^ 2 = A)
    (hpos : 0 < A) (hbound : 3 * A ^ 2 ≤ 4 * a) (hk1 : -a ≤ 2 * c12) (hk2 : 2 * c12 ≤ a) :
    c22 < a := by
  by_contra h
  rw [not_lt] at h
  have e0 : 0 ≤ (a - 2 * c12) * (a + 2 * c12) := mul_nonneg (by linarith) (by linarith)
  have e2 : a * a ≤ c22 * a := mul_le_mul_of_nonneg_right h (by linarith)
  have e3 : 3 * a ^ 2 ≤ 4 * A := by nlinarith
  have e3' : 2 * a ≤ a * a := mul_le_mul_of_nonneg_right hge (by linarith)
  have e4 : 3 * a ≤ 2 * A := by nlinarith
  have e5 : 9 * A ^ 2 ≤ 8 * A := by linarith
  have e6 : 0 ≤ A * (A - 1) := mul_nonneg hpos.le (by linarith)
  nlinarith

/-! Ternary forms. -/

/-- The ternary quadratic form with the given coefficients. -/
def tform (a11 a12 a13 a22 a23 a33 x y z : ℤ) : ℤ :=
  a11 * x ^ 2 + a22 * y ^ 2 + a33 * z ^ 2 + 2 * a12 * x * y + 2 * a13 * x * z + 2 * a23 * y * z

/-- The function is a sum of three squares of integer linear forms. -/
def IsSum3 (f : ℤ → ℤ → ℤ → ℤ) : Prop :=
  ∃ u11 u12 u13 u21 u22 u23 u31 u32 u33 : ℤ, ∀ x y z : ℤ,
    f x y z = (u11 * x + u12 * y + u13 * z) ^ 2 + (u21 * x + u22 * y + u23 * z) ^ 2 +
      (u31 * x + u32 * y + u33 * z) ^ 2

theorem IsSum3.of_subst {f g : ℤ → ℤ → ℤ → ℤ} (m11 m12 m13 m21 m22 m23 m31 m32 m33 : ℤ)
    (hfg : ∀ x y z : ℤ, f x y z = g (m11 * x + m12 * y + m13 * z)
      (m21 * x + m22 * y + m23 * z) (m31 * x + m32 * y + m33 * z))
    (h : IsSum3 g) : IsSum3 f := by
  obtain ⟨u11, u12, u13, u21, u22, u23, u31, u32, u33, hu⟩ := h
  refine ⟨u11 * m11 + u12 * m21 + u13 * m31, u11 * m12 + u12 * m22 + u13 * m32,
    u11 * m13 + u12 * m23 + u13 * m33, u21 * m11 + u22 * m21 + u23 * m31,
    u21 * m12 + u22 * m22 + u23 * m32, u21 * m13 + u22 * m23 + u23 * m33,
    u31 * m11 + u32 * m21 + u33 * m31, u31 * m12 + u32 * m22 + u33 * m32,
    u31 * m13 + u32 * m23 + u33 * m33, ?_⟩
  intro x y z
  rw [hfg, hu]
  ring

/-- The case of leading coefficient one. -/
theorem tern_one (a12 a13 a22 a23 a33 : ℤ) (h2 : 0 < a22 - a12 ^ 2)
    (h3 : a22 * a33 + 2 * a12 * a13 * a23 - a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1) :
    IsSum3 (tform 1 a12 a13 a22 a23 a33) := by
  have hD : (a22 - a12 ^ 2) * (a33 - a13 ^ 2) - (a23 - a12 * a13) ^ 2 = 1 := by
    linear_combination h3
  obtain ⟨p, q, r, s, hd, hpos, hl, hu, hle, hdet⟩ :=
    bred_bound (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) h2 (by rw [hD]; norm_num)
  rw [hD] at hdet
  obtain ⟨A', hA'⟩ : ∃ A', A' = bA (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) p r :=
    ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ :
      ∃ B', B' = bB (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) p q r s := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C', C' = bA (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) q s :=
    ⟨_, rfl⟩
  rw [← hA'] at hpos hl hu hdet hle
  rw [← hB'] at hl hu hdet
  rw [← hC'] at hle hdet
  have hA1 : A' = 1 := by nlinarith
  subst hA1
  have hB0 : B' = 0 := by omega
  subst hB0
  have hC1 : C' = 1 := by linarith
  subst hC1
  simp only [bA, bB] at hA' hB' hC'
  refine ⟨1, a12, a13, 0, s, -q, 0, -r, p, ?_⟩
  intro x y z
  simp only [tform]
  linear_combination
    (-((a22 - a12 ^ 2) * y ^ 2 + 2 * (a23 - a12 * a13) * y * z + (a33 - a13 ^ 2) * z ^ 2) *
      (p * s - q * r + 1)) * hd - (s * y - q * z) ^ 2 * hA' -
      2 * (s * y - q * z) * (-r * y + p * z) * hB' - (-r * y + p * z) ^ 2 * hC'

theorem tern : ∀ n : ℕ, ∀ a11 a12 a13 a22 a23 a33 : ℤ, a11 ≤ n → 0 < a11 →
    0 < a11 * a22 - a12 ^ 2 →
    a11 * a22 * a33 + 2 * a12 * a13 * a23 - a11 * a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1 →
    IsSum3 (tform a11 a12 a13 a22 a23 a33) := by
  intro n
  induction n with
  | zero =>
    intro a11 a12 a13 a22 a23 a33 h0 h1 _ _
    exfalso
    omega
  | succ n ih =>
    intro a11 a12 a13 a22 a23 a33 hn h1 h2 h3
    by_cases hone : a11 = 1
    · subst hone
      exact tern_one a12 a13 a22 a23 a33 (by linarith) (by linarith)
    have hge : 2 ≤ a11 := by omega
    have hD : (a11 * a22 - a12 ^ 2) * (a11 * a33 - a13 ^ 2) - (a11 * a23 - a12 * a13) ^ 2 =
        a11 := by linear_combination a11 * h3
    obtain ⟨p, q, r, s, hd, hpos, hl, hu, hle, hdet⟩ :=
      bred_bound (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) h2
        (by rw [hD]; exact h1)
    rw [hD] at hdet
    obtain ⟨b12, hb12⟩ : ∃ b12, b12 = a12 * p + a13 * r := ⟨_, rfl⟩
    obtain ⟨b13, hb13⟩ : ∃ b13, b13 = a12 * q + a13 * s := ⟨_, rfl⟩
    obtain ⟨b22, hb22⟩ : ∃ b22, b22 = a22 * p ^ 2 + 2 * a23 * p * r + a33 * r ^ 2 := ⟨_, rfl⟩
    obtain ⟨b23, hb23⟩ : ∃ b23, b23 = a22 * p * q + a23 * (p * s + q * r) + a33 * r * s :=
      ⟨_, rfl⟩
    obtain ⟨b33, hb33⟩ : ∃ b33, b33 = a22 * q ^ 2 + 2 * a23 * q * s + a33 * s ^ 2 := ⟨_, rfl⟩
    obtain ⟨k, hk1, hk2⟩ := round_exists a11 b12 h1
    obtain ⟨c12, hc12⟩ : ∃ c12, c12 = b12 - k * a11 := ⟨_, rfl⟩
    obtain ⟨c22, hc22⟩ : ∃ c22, c22 = b22 - 2 * k * b12 + k ^ 2 * a11 := ⟨_, rfl⟩
    obtain ⟨c23, hc23⟩ : ∃ c23, c23 = b23 - k * b13 := ⟨_, rfl⟩
    rw [← hc12] at hk1 hk2
    obtain ⟨A', hA'⟩ :
        ∃ A', A' = bA (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) p r :=
      ⟨_, rfl⟩
    obtain ⟨B', hB'⟩ : ∃ B', B' =
        bB (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) p q r s :=
      ⟨_, rfl⟩
    obtain ⟨C', hC'⟩ :
        ∃ C', C' = bA (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) q s :=
      ⟨_, rfl⟩
    rw [← hA'] at hpos hl hu hdet hle
    rw [← hB'] at hl hu hdet
    rw [← hC'] at hle hdet
    have hbound : 3 * A' ^ 2 ≤ 4 * a11 := aux_bound A' B' C' a11 hpos hl hu hle hdet
    have hminor : c22 * a11 - c12 ^ 2 = A' := by
      rw [hA']; subst hc12 hc22 hb12 hb22; simp only [bA]; ring
    have hc22pos : 0 < c22 := by
      by_contra h
      rw [not_lt] at h
      have e1 := mul_nonneg h1.le (neg_nonneg.mpr h)
      have e2 := sq_nonneg c12
      clear ih hdet hD hb12 hb13 hb22 hb23 hb33 hc12 hc22 hc23 hA' hB' hC'
      nlinarith
    have hlt : c22 < a11 := aux_lt a11 c22 c12 A' hge hminor hpos hbound hk1 hk2
    have hdet3 : c22 * a11 * b33 + 2 * c12 * c23 * b13 - c22 * b13 ^ 2 - a11 * c23 ^ 2 -
        b33 * c12 ^ 2 = 1 := by
      have e : c22 * a11 * b33 + 2 * c12 * c23 * b13 - c22 * b13 ^ 2 - a11 * c23 ^ 2 -
          b33 * c12 ^ 2 =
          (a11 * a22 * a33 + 2 * a12 * a13 * a23 - a11 * a23 ^ 2 - a22 * a13 ^ 2 -
            a33 * a12 ^ 2) * (p * s - q * r) ^ 2 := by
        subst hc12 hc22 hc23 hb12 hb13 hb22 hb23 hb33; ring
      rw [e, h3, hd]; norm_num
    have hIH := ih c22 c12 c23 a11 b13 b33 (by omega) hc22pos (by rw [hminor]; exact hpos) hdet3
    refine IsSum3.of_subst 0 s (-q) 1 (k * s) (-(k * q)) 0 (-r) p ?_ hIH
    intro x y z
    subst hc12 hc22 hc23 hb12 hb13 hb22 hb23 hb33
    simp only [tform]
    linear_combination
      (-(a22 * y ^ 2 + a33 * z ^ 2 + 2 * a23 * y * z) * (p * s - q * r + 1) -
        2 * a12 * x * y - 2 * a13 * x * z) * hd

theorem forms_main (a11 a12 a13 a22 a23 a33 : ℤ) (h1 : 0 < a11) (h2 : 0 < a11 * a22 - a12 ^ 2)
    (h3 : a11 * a22 * a33 + 2 * a12 * a13 * a23 - a11 * a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1) :
    ∃ u11 u12 u13 u21 u22 u23 u31 u32 u33 : ℤ, ∀ x y z : ℤ,
      a11 * x ^ 2 + a22 * y ^ 2 + a33 * z ^ 2 + 2 * a12 * x * y + 2 * a13 * x * z + 2 * a23 * y * z =
        (u11 * x + u12 * y + u13 * z) ^ 2 + (u21 * x + u22 * y + u23 * z) ^ 2 + (u31 * x + u32 * y + u33 * z) ^ 2 :=
  tern a11.toNat a11 a12 a13 a22 a23 a33 (Int.self_le_toNat a11) h1 h2 h3

end ThreeSquares

/-! ## C_Arith -/

namespace ThreeSquares

open scoped NumberTheorySymbols

/-- If the Jacobi symbol of `-d` at a prime `p` is one, then `-d` is a square mod `p`. -/
lemma exists_sq_of_jacobi (p d : ℕ) (hp : p.Prime) (h : J(-(d : ℤ) | p) = 1) :
    ∃ b : ℤ, (p : ℤ) ∣ b ^ 2 + d := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym] at h
  have h0 : ((-(d : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    rw [(legendreSym.eq_zero_iff p _).mpr h0] at h
    exact absurd h (by norm_num)
  obtain ⟨x, hx⟩ := (legendreSym.eq_one_iff p h0).mp h
  refine ⟨(x.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hx ⊢
  rw [ZMod.natCast_zmod_val]
  linear_combination -hx

/-- Splitting off the sign. -/
lemma jacobi_neg (p d : ℕ) : J(-(d : ℤ) | p) = J(-1 | p) * J((d : ℤ) | p) := by
  rw [← jacobiSym.mul_left, neg_one_mul]

/-- First reciprocity computation: `p` and `d` both `1` mod `4`, `p = -1` mod `d`. -/
lemma jacobi_case_one (p d : ℕ) (hp4 : p % 4 = 1) (hd4 : d % 4 = 1) (hdvd : d ∣ p + 1) :
    J(-(d : ℤ) | p) = 1 := by
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hdodd : Odd d := Nat.odd_iff.mpr (by omega)
  have h1 : J(-1 | p) = 1 := by
    rw [jacobiSym.at_neg_one hpodd, ZMod.χ₄_nat_one_mod_four hp4]
  have h2 : J((d : ℤ) | p) = J((p : ℤ) | d) :=
    jacobiSym.quadratic_reciprocity_one_mod_four hd4 hpodd
  have h3 : J((p : ℤ) | d) = J(-1 | d) := by
    apply jacobiSym.mod_left'
    refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ?_)
    have e : (p : ℤ) - -1 = ((p + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    exact Int.natCast_dvd_natCast.mpr hdvd
  have h4 : J(-1 | d) = 1 := by
    rw [jacobiSym.at_neg_one hdodd, ZMod.χ₄_nat_one_mod_four hd4]
  rw [jacobi_neg, h1, h2, h3, h4]; rfl

/-- If `2 p = -1` mod `d` and `d` is `1` or `3` mod `8`, then `p` has Jacobi symbol one at `d`. -/
lemma jacobi_p_d (p d : ℕ) (hd8 : d % 8 = 1 ∨ d % 8 = 3) (hdvd : d ∣ 2 * p + 1) :
    J((p : ℤ) | d) = 1 := by
  have hdodd : Odd d := Nat.odd_iff.mpr (by omega)
  have h3 : J(2 * (p : ℤ) | d) = J(-1 | d) := by
    apply jacobiSym.mod_left'
    refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ?_)
    have e : 2 * (p : ℤ) - -1 = ((2 * p + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    exact Int.natCast_dvd_natCast.mpr hdvd
  rw [jacobiSym.mul_left, jacobiSym.at_two hdodd, jacobiSym.at_neg_one hdodd,
    ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four] at h3
  rcases hd8 with h | h
  · have h2 : d % 2 = 1 := by omega
    have h4 : d % 4 = 1 := by omega
    simpa [h, h2, h4] using h3
  · have h2 : d % 2 = 1 := by omega
    have h4 : d % 4 = 3 := by omega
    simpa [h, h2, h4] using h3

/-- Second reciprocity computation. -/
lemma jacobi_case_two (p d : ℕ)
    (hres : (p % 4 = 1 ∧ (d % 8 = 1 ∨ d % 8 = 3)) ∨ (p % 4 = 3 ∧ d % 8 = 3))
    (hdvd : d ∣ 2 * p + 1) : J(-(d : ℤ) | p) = 1 := by
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hdodd : Odd d := Nat.odd_iff.mpr (by omega)
  have hpd : J((p : ℤ) | d) = 1 := jacobi_p_d p d (by omega) hdvd
  rw [jacobi_neg, jacobiSym.at_neg_one hpodd]
  rcases hres with ⟨hp4, -⟩ | ⟨hp4, hd8⟩
  · rw [ZMod.χ₄_nat_one_mod_four hp4,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 hdodd, hpd]; rfl
  · have hd4 : d % 4 = 3 := by omega
    rw [ZMod.χ₄_nat_three_mod_four hp4,
      jacobiSym.quadratic_reciprocity_three_mod_four hd4 hp4, hpd]; rfl

/-- Dirichlet in the shape we need. -/
lemma exists_prime_in_progression (N r : ℕ) (hN : 0 < N) (hr : r.Coprime (4 * N))
    (hlt : r < 4 * N) : ∃ p j : ℕ, p.Prime ∧ p = 4 * N * j + r := by
  obtain ⟨p, -, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * N) (a := r) (by omega) hr
  refine ⟨p, p / (4 * N), hp, ?_⟩
  have h1 := Nat.div_add_mod p (4 * N)
  have h2 : p % (4 * N) = r := by
    have : p % (4 * N) = r % (4 * N) := hmod
    rw [this, Nat.mod_eq_of_lt hlt]
  rw [h2] at h1
  exact h1.symm

/-- Coprimality from a linear relation. -/
lemma coprime_four_mul (N r a b : ℕ) (hodd : r % 2 = 1) (h : a * r + 1 = b * N) :
    r.Coprime (4 * N) := by
  apply Nat.Coprime.mul_right
  · have : Nat.Coprime r (2 ^ 2) :=
      Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd))
    simpa using this
  · have hg1 : Nat.gcd r N ∣ a * r := Dvd.dvd.mul_left (Nat.gcd_dvd_left r N) a
    have hg2 : Nat.gcd r N ∣ a * r + 1 := by
      rw [h]; exact Dvd.dvd.mul_left (Nat.gcd_dvd_right r N) b
    exact Nat.dvd_one.mp ((Nat.dvd_add_right hg1).mp hg2)

/-- Lifting a root mod an odd `p` to a root mod `2 p`. -/
lemma lift_two (p d : ℕ) (hp2 : p % 2 = 1) (hd : d % 2 = 1) (b0 : ℤ)
    (h : (p : ℤ) ∣ b0 ^ 2 + d) : ∃ b : ℤ, (2 * p : ℤ) ∣ b ^ 2 + d := by
  obtain ⟨b, hb2, hb⟩ : ∃ b : ℤ, b % 2 = 1 ∧ (p : ℤ) ∣ b ^ 2 + d := by
    rcases Int.emod_two_eq_zero_or_one b0 with h0 | h1
    · refine ⟨b0 + p, by omega, ?_⟩
      have : (b0 + p) ^ 2 + (d : ℤ) = (b0 ^ 2 + d) + p * (2 * b0 + p) := by ring
      rw [this]
      exact dvd_add h (dvd_mul_right _ _)
    · exact ⟨b0, h1, h⟩
  refine ⟨b, ?_⟩
  have hcop : IsCoprime (2 : ℤ) (p : ℤ) := by
    have : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hp2)
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr this
  apply hcop.mul_dvd _ hb
  obtain ⟨k, hk⟩ : ∃ k : ℤ, b = 2 * k + 1 := ⟨b / 2, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (d : ℤ) = 2 * m + 1 := ⟨(d : ℤ) / 2, by omega⟩
  exact ⟨2 * k ^ 2 + 2 * k + m + 1, by rw [hk, hm]; ring⟩

/-- The odd case, uniformly in the auxiliary data. -/
lemma arith_odd (N r c : ℕ) (hN : 2 ≤ N) (hrel : 2 * r + 1 = c * N) (hc : c % 2 = 1)
    (hres : (r % 4 = 1 ∧ (c % 8 = 1 ∨ c % 8 = 3)) ∨ (r % 4 = 3 ∧ c % 8 = 3))
    (hlt : r < 4 * N) :
    ∃ d b : ℤ, 0 < d ∧ 0 < d * N - 1 ∧ (d * N - 1) ∣ b ^ 2 + d := by
  have hcop : r.Coprime (4 * N) := coprime_four_mul N r 2 c (by omega) hrel
  obtain ⟨p, j, hp, hpeq⟩ := exists_prime_in_progression N r (by omega) hcop hlt
  have hp4 : p % 4 = r % 4 := by
    rw [hpeq, mul_assoc, Nat.mul_add_mod]
  have hdN : (8 * j + c) * N = 2 * p + 1 := by
    rw [hpeq]; linear_combination -hrel
  have hd8 : (8 * j + c) % 8 = c % 8 := by rw [Nat.mul_add_mod]
  have hjac : J(-((8 * j + c : ℕ) : ℤ) | p) = 1 :=
    jacobi_case_two p (8 * j + c) (by omega) ⟨N, hdN.symm⟩
  obtain ⟨b0, hb0⟩ := exists_sq_of_jacobi p (8 * j + c) hp hjac
  obtain ⟨b, hb⟩ := lift_two p (8 * j + c) (by omega) (by omega) b0 hb0
  have hdN' : (((8 * j + c : ℕ) : ℤ)) * N - 1 = 2 * p := by
    have : (((8 * j + c) * N : ℕ) : ℤ) = ((2 * p + 1 : ℕ) : ℤ) := by rw [hdN]
    push_cast at this ⊢
    linarith
  refine ⟨((8 * j + c : ℕ) : ℤ), b, ?_, ?_, ?_⟩
  · have : 0 < 8 * j + c := by omega
    exact_mod_cast this
  · rw [hdN']
    have := hp.pos
    positivity
  · rw [hdN']; exact hb

/-- The case `N = 2` mod `4`. -/
lemma arith_even (N : ℕ) (hN : N % 4 = 2) :
    ∃ d b : ℤ, 0 < d ∧ 0 < d * N - 1 ∧ (d * N - 1) ∣ b ^ 2 + d := by
  obtain ⟨r, rfl⟩ : ∃ r, N = r + 1 := ⟨N - 1, by omega⟩
  have hcop : r.Coprime (4 * (r + 1)) := coprime_four_mul (r + 1) r 1 1 (by omega) (by ring)
  obtain ⟨p, j, hp, hpeq⟩ := exists_prime_in_progression (r + 1) r (by omega) hcop (by omega)
  have hp4 : p % 4 = 1 := by
    rw [hpeq, mul_assoc, Nat.mul_add_mod]; omega
  have hdN : (4 * j + 1) * (r + 1) = p + 1 := by
    rw [hpeq]; ring
  have hjac : J(-((4 * j + 1 : ℕ) : ℤ) | p) = 1 :=
    jacobi_case_one p (4 * j + 1) hp4 (by omega) ⟨r + 1, hdN.symm⟩
  obtain ⟨b, hb⟩ := exists_sq_of_jacobi p (4 * j + 1) hp hjac
  have hdN' : (((4 * j + 1 : ℕ) : ℤ)) * ((r + 1 : ℕ) : ℤ) - 1 = p := by
    have : (((4 * j + 1) * (r + 1) : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) := by rw [hdN]
    push_cast at this ⊢
    linarith
  refine ⟨((4 * j + 1 : ℕ) : ℤ), b, ?_, ?_, ?_⟩
  · have : 0 < 4 * j + 1 := by omega
    exact_mod_cast this
  · rw [hdN']
    exact_mod_cast hp.pos
  · rw [hdN']; exact hb

theorem arith_main (n : ℤ) (hn : 2 ≤ n) (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) :
    ∃ d b : ℤ, 0 < d ∧ 0 < d * n - 1 ∧ (d * n - 1) ∣ b ^ 2 + d := by
  lift n to ℕ using by omega
  have hN : 2 ≤ n := by exact_mod_cast hn
  have hcases : n % 4 = 2 ∨ n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 := by omega
  rcases hcases with h | h | h | h
  · exact arith_even n h
  · exact arith_odd n ((3 * n - 1) / 2) 3 hN (by omega) (by omega) (by omega) (by omega)
  · exact arith_odd n ((n - 1) / 2) 1 hN (by omega) (by omega) (by omega) (by omega)
  · exact arith_odd n ((3 * n - 1) / 2) 3 hN (by omega) (by omega) (by omega) (by omega)

end ThreeSquares

/-! ## D_Main -/

namespace ThreeSquares


/-- A nonnegative integer that is not divisible by 4 and not 7 mod 8 is a sum of three squares. -/
theorem sum_three_sq_of_good (n : ℤ) (hn : 0 ≤ n) (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  rcases lt_or_ge n 2 with hlt | hge
  · have h1 : n = 1 := by omega
    exact ⟨1, 0, 0, by rw [h1]; norm_num⟩
  · obtain ⟨d, b, hd, hdn, a11, ha11⟩ := arith_main n hge h4 h8
    have hpos : 0 < a11 := by
      have hb : 0 < b ^ 2 + d := by positivity
      rw [ha11] at hb
      by_contra hneg
      have : (d * n - 1) * a11 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hdn.le (not_lt.mp hneg)
      linarith
    obtain ⟨u11, u12, u13, u21, u22, u23, u31, u32, u33, hU⟩ :=
      forms_main a11 b 1 (d * n - 1) 0 n hpos
        (by
          have e : a11 * (d * n - 1) - b ^ 2 = d := by linear_combination (-1 : ℤ) * ha11
          rw [e]; exact hd) (by linear_combination (-n) * ha11)
    refine ⟨u13, u23, u33, ?_⟩
    have := hU 0 0 1
    linear_combination -this

end ThreeSquares
open OMA.S_oeis_a003679
namespace PentagonalLifts
private theorem sign_adjust (x y z : ℤ) (h : x%3≠0 ∨ y%3≠0 ∨ z%3≠0) :
    ∃ a b c : ℤ, a^2+b^2+c^2=x^2+y^2+z^2 ∧ (a+2*b+2*c)%3≠0 := by
  by_cases hh : (x+2*y+2*z)%3=0
  · rcases h with h|h|h
    · exact ⟨-x,y,z,by ring,by omega⟩
    · exact ⟨x,-y,z,by ring,by omega⟩
    · exact ⟨x,y,-z,by ring,by omega⟩
  · exact ⟨x,y,z,rfl,hh⟩

private theorem primitive_rep (n : ℕ) (hn : n%8=3) :
    ∃ x y z : ℤ, x^2+y^2+z^2=(n:ℤ) ∧ (x%3≠0 ∨ y%3≠0 ∨ z%3≠0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h9 : 9 ∣ n
    · obtain ⟨m,rfl⟩ := h9
      obtain ⟨x,y,z,hs,hp⟩ := ih m (by omega) (by omega)
      obtain ⟨a,b,c,he,hprim⟩ := sign_adjust x y z hp
      refine ⟨a+2*b+2*c,2*a+b-2*c,-2*a+2*b-c,?_,Or.inl hprim⟩
      push_cast
      linear_combination 9*(he.trans hs)
    · obtain ⟨x,y,z,hs⟩ := ThreeSquares.sum_three_sq_of_good (n:ℤ) (by positivity) (by omega) (by omega)
      refine ⟨x,y,z,hs,?_⟩
      by_contra! hbad
      obtain ⟨hx,hy,hz⟩ := hbad
      have ex : x=3*(x/3) := by omega
      have ey : y=3*(y/3) := by omega
      have ez : z=3*(z/3) := by omega
      have hd : (9:ℤ) ∣ (n:ℤ) := by
        refine ⟨(x/3)^2+(y/3)^2+(z/3)^2,?_⟩
        calc
          (n:ℤ) = x^2+y^2+z^2 := hs.symm
          _ = (3*(x/3))^2+(3*(y/3))^2+(3*(z/3))^2 := by
            calc
              _ = (3*(x/3))^2+y^2+z^2 := congrArg (fun v : ℤ => v^2+y^2+z^2) ex
              _ = (3*(x/3))^2+(3*(y/3))^2+z^2 := congrArg (fun v : ℤ => (3*(x/3))^2+v^2+z^2) ey
              _ = _ := congrArg (fun v : ℤ => (3*(x/3))^2+(3*(y/3))^2+v^2) ez
          _ = _ := by ring
      exact h9 (by exact_mod_cast hd)

private theorem sq_mod_three (a : ℤ) :
    (a%3=0 ∧ a^2%3=0) ∨ (a%3≠0 ∧ a^2%3=1) := by
  have h : a%3=0 ∨ a%3=1 ∨ a%3=2 := by omega
  rcases h with h|h|h <;> simp [pow_two,Int.mul_emod,h]

private theorem to_shift (a : ℤ) (h2 : a%2=1) (h3 : a%3≠0) :
    ∃ x : ℤ, (6*x-1)^2=a^2 := by
  by_cases h : a%6=5
  · refine ⟨(a+1)/6,?_⟩
    rw [show 6*((a+1)/6)-1=a by omega]
  · have h2' := Int.emod_emod_of_dvd a (show (2:ℤ) ∣ 6 by decide)
    have h3' := Int.emod_emod_of_dvd a (show (3:ℤ) ∣ 6 by decide)
    have ha : a%6=1 := by
      have ht : 0 ≤ a%6 := Int.emod_nonneg _ (by decide)
      have hu : a%6 < 6 := Int.emod_lt_of_pos _ (by decide)
      interval_cases hv : a%6 <;> simp_all
      exact h3 (Int.dvd_of_emod_eq_zero h3'.symm)
    refine ⟨(1-a)/6,?_⟩
    rw [show 6*((1-a)/6)-1 = -a by omega]
    ring

private theorem generalized (n : ℕ) : ∃ x y z : ℤ,
    (6*x-1)^2+(6*y-1)^2+(6*z-1)^2=24*(n:ℤ)+3 := by
  obtain ⟨a,b,c,hs,hprim⟩ := primitive_rep (24*n+3) (by omega)
  push_cast at hs
  have h8 : a^2%8=1 ∧ b^2%8=1 ∧ c^2%8=1 := by
    rcases ThreeSquares.sq_mod_eight a with h|h|h <;>
      rcases ThreeSquares.sq_mod_eight b with h'|h'|h' <;>
      rcases ThreeSquares.sq_mod_eight c with h''|h''|h'' <;> omega
  have odd (v : ℤ) (hv : v^2%8=1) : v%2=1 := by
    rcases ThreeSquares.sq_mod_four v with ⟨_,h⟩ | ⟨h,_⟩ <;> omega
  have h3 : a%3≠0 ∧ b%3≠0 ∧ c%3≠0 := by
    rcases sq_mod_three a with h|h <;> rcases sq_mod_three b with h'|h' <;>
      rcases sq_mod_three c with h''|h'' <;> omega
  obtain ⟨x,hx⟩ := to_shift a (odd _ h8.1) h3.1
  obtain ⟨y,hy⟩ := to_shift b (odd _ h8.2.1) h3.2.1
  obtain ⟨z,hz⟩ := to_shift c (odd _ h8.2.2) h3.2.2
  exact ⟨x,y,z,by rw [hx,hy,hz,hs]⟩
private def shift (x : ℤ) : ℤ := 6 * x - 1

private def shiftedAbs (x : ℤ) : ℤ := |shift x|

private theorem shiftedAbs_cases (x : ℤ) :
    shiftedAbs x = if 0 < x then 6 * x - 1 else 1 - 6 * x := by
  by_cases hx : 0 < x
  · simp [shiftedAbs, shift, hx, abs_of_pos (show 0 < 6 * x - 1 from by omega)]
  · simp [shiftedAbs, shift, hx, abs_of_nonpos (show 6 * x - 1 ≤ 0 from by omega)]

private theorem sort_three (x y z : ℤ) :
    ∃ a b c : ℤ, shiftedAbs c ≤ shiftedAbs b ∧ shiftedAbs b ≤ shiftedAbs a ∧
      shift a ^ 2 + shift b ^ 2 + shift c ^ 2 = shift x ^ 2 + shift y ^ 2 + shift z ^ 2 := by
  by_cases hxy : shiftedAbs y ≤ shiftedAbs x
  · by_cases hyz : shiftedAbs z ≤ shiftedAbs y
    · exact ⟨x, y, z, hyz, hxy, rfl⟩
    by_cases hxz : shiftedAbs z ≤ shiftedAbs x
    · exact ⟨x, z, y, by omega, hxz, by ring⟩
    · exact ⟨z, x, y, hxy, by omega, by ring⟩
  · by_cases hxz : shiftedAbs z ≤ shiftedAbs x
    · exact ⟨y, x, z, hxz, by omega, by ring⟩
    by_cases hyz : shiftedAbs z ≤ shiftedAbs y
    · exact ⟨y, z, x, by omega, hyz, by ring⟩
    · exact ⟨z, y, x, by omega, by omega, by ring⟩

private theorem pent_square (a : ℕ) :
    24 * (pent a : ℤ) + 1 = shift (a : ℤ) ^ 2 := by
  by_cases h : a = 0
  · subst a
    decide
  have hle : 1 ≤ 3 * a := by omega
  have he : 2 ∣ a * (3 * a - 1) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.mul_mod]
    by_cases hm : a % 2 = 0
    · simp [hm]
    · have hm' : (3 * a - 1) % 2 = 0 := by omega
      simp [hm']
  have hcancel := Nat.div_mul_cancel he
  have hc : (pent a * 2 : ℕ) = a * (3 * a - 1) := hcancel
  have hz := congrArg (fun t : ℕ => (t : ℤ)) hc
  push_cast [Nat.cast_sub hle] at hz
  unfold shift
  linear_combination 12 * hz

/-!
Let u = 42t+2 and v = 18t+1. The Pythagorean triple A = u²−v²,
B = 2uv, C = u²+v² has C = 2088t²+204t+5. At t=0 it is (3,4,5).
In each of the eight ordered sign cones, take the multiplier-25 matrix
from H1. Replace 25,24,20,16,15,12,9,7 respectively by
C²,2AB,BC,B²,AC,AB,A²,B²−A², retaining the signs. It remains a
similarity with scale C². Its row sums remain 1 modulo 6.

The map functions below give the resulting positive indices directly:
if R is one row of the corresponding matrix, the index is
R·(x,y,z) + (1−sum R)/6. Each integral polynomial is in Horner form.
Write X≥Y≥Z for the ordered absolute values of the three shifts.
An output shift is the sum of its signed row-prefix sums times
(X−Y), (Y−Z), and Z. All coefficients of those three polynomials
are nonnegative. This proves positivity uniformly for every t.
-/
private theorem row_positive (U V W α β γ a : ℤ) (hU : 0≤U) (hV : 0≤V) (hW : 0≤W)
    (hα : 0≤α) (hβ : 0≤β) (hγ : 0≤γ) (he : shift a=α*U+β*V+γ*W) : 0<a := by
  have h : 0≤α*U+β*V+γ*W := by positivity
  rw [←he] at h
  unfold shift at h
  omega

private def map0_0 (t x y z : ℤ) : ℤ := (((((4359744*t+851904)*t+62496)*t+2040)*t+25))*z+(((((-726624*t-141984)*t-10416)*t-340)*t-4))
private def map0_1 (t x y z : ℤ) : ℤ := (((((4359744*t+851904)*t+62496)*t+2040)*t+25))*y+(((((-726624*t-141984)*t-10416)*t-340)*t-4))
private def map0_2 (t x y z : ℤ) : ℤ := (((((4359744*t+851904)*t+62496)*t+2040)*t+25))*x+(((((-726624*t-141984)*t-10416)*t-340)*t-4))
private def map1_0 (t x y z : ℤ) : ℤ := (((((212544*t+91584)*t+10368)*t+456)*t+7))*y+(((((-4354560*t-848448)*t-61776)*t-1992)*t-24))*z+(((((690336*t+126144)*t+8568)*t+256)*t+3))
private def map1_1 (t x y z : ℤ) : ℤ := (((((4354560*t+848448)*t+61776)*t+1992)*t+24))*y+(((((212544*t+91584)*t+10368)*t+456)*t+7))*z+(((((-761184*t-156672)*t-12024)*t-408)*t-5))
private def map1_2 (t x y z : ℤ) : ℤ := (((((4359744*t+851904)*t+62496)*t+2040)*t+25))*x+(((((-726624*t-141984)*t-10416)*t-340)*t-4))
private def map2_0 (t x y z : ℤ) : ℤ := (((((4359744*t+851904)*t+62496)*t+2040)*t+25))*z+(((((-726624*t-141984)*t-10416)*t-340)*t-4))
private def map2_1 (t x y z : ℤ) : ℤ := (((((212544*t+91584)*t+10368)*t+456)*t+7))*x+(((((-4354560*t-848448)*t-61776)*t-1992)*t-24))*y+(((((690336*t+126144)*t+8568)*t+256)*t+3))
private def map2_2 (t x y z : ℤ) : ℤ := (((((4354560*t+848448)*t+61776)*t+1992)*t+24))*x+(((((212544*t+91584)*t+10368)*t+456)*t+7))*y+(((((-761184*t-156672)*t-12024)*t-408)*t-5))
private def map3_0 (t x y z : ℤ) : ℤ := (((((-3157056*t-634176)*t-47736)*t-1596)*t-20))*y+(((((3006720*t+569376)*t+40392)*t+1272)*t+15))*z+(((((25056*t+10800)*t+1224)*t+54)*t+1))
private def map3_1 (t x y z : ℤ) : ℤ := (((((-3006720*t-569376)*t-40392)*t-1272)*t-15))*y+(((((-3157056*t-634176)*t-47736)*t-1596)*t-20))*z+(((((1027296*t+200592)*t+14688)*t+478)*t+6))
private def map3_2 (t x y z : ℤ) : ℤ := (((((4359744*t+851904)*t+62496)*t+2040)*t+25))*x+(((((-726624*t-141984)*t-10416)*t-340)*t-4))
private def map4_0 (t x y z : ℤ) : ℤ := (((((-3157056*t-634176)*t-47736)*t-1596)*t-20))*x+(((((-3006720*t-569376)*t-40392)*t-1272)*t-15))*y+(((((1027296*t+200592)*t+14688)*t+478)*t+6))
private def map4_1 (t x y z : ℤ) : ℤ := (((((-2177280*t-424224)*t-30888)*t-996)*t-12))*x+(((((2286144*t+471744)*t+36432)*t+1248)*t+16))*y+(((((3006720*t+569376)*t+40392)*t+1272)*t+15))*z+(((((-519264*t-102816)*t-7656)*t-254)*t-3))
private def map4_2 (t x y z : ℤ) : ℤ := (((((-2073600*t-380160)*t-26064)*t-792)*t-9))*x+(((((2177280*t+424224)*t+30888)*t+996)*t+12))*y+(((((-3157056*t-634176)*t-47736)*t-1596)*t-20))*z+(((((508896*t+98352)*t+7152)*t+232)*t+3))
private def map5_0 (t x y z : ℤ) : ℤ := (((((-3157056*t-634176)*t-47736)*t-1596)*t-20))*x+(((((-3006720*t-569376)*t-40392)*t-1272)*t-15))*y+(((((1027296*t+200592)*t+14688)*t+478)*t+6))
private def map5_1 (t x y z : ℤ) : ℤ := (((((-2177280*t-424224)*t-30888)*t-996)*t-12))*x+(((((2286144*t+471744)*t+36432)*t+1248)*t+16))*y+(((((3006720*t+569376)*t+40392)*t+1272)*t+15))*z+(((((-519264*t-102816)*t-7656)*t-254)*t-3))
private def map5_2 (t x y z : ℤ) : ℤ := (((((-2073600*t-380160)*t-26064)*t-792)*t-9))*x+(((((2177280*t+424224)*t+30888)*t+996)*t+12))*y+(((((-3157056*t-634176)*t-47736)*t-1596)*t-20))*z+(((((508896*t+98352)*t+7152)*t+232)*t+3))
private def map6_0 (t x y z : ℤ) : ℤ := (((((-3157056*t-634176)*t-47736)*t-1596)*t-20))*x+(((((-2073600*t-380160)*t-26064)*t-792)*t-9))*y+(((((-2177280*t-424224)*t-30888)*t-996)*t-12))*z+(((((1234656*t+239760)*t+17448)*t+564)*t+7))
private def map6_1 (t x y z : ℤ) : ℤ := (((((-3006720*t-569376)*t-40392)*t-1272)*t-15))*x+(((((2177280*t+424224)*t+30888)*t+996)*t+12))*y+(((((2286144*t+471744)*t+36432)*t+1248)*t+16))*z+(((((-242784*t-54432)*t-4488)*t-162)*t-2))
private def map6_2 (t x y z : ℤ) : ℤ := (((((-3157056*t-634176)*t-47736)*t-1596)*t-20))*y+(((((3006720*t+569376)*t+40392)*t+1272)*t+15))*z+(((((25056*t+10800)*t+1224)*t+54)*t+1))
private def map7_0 (t x y z : ℤ) : ℤ := (((((-3157056*t-634176)*t-47736)*t-1596)*t-20))*x+(((((2073600*t+380160)*t+26064)*t+792)*t+9))*y+(((((-2177280*t-424224)*t-30888)*t-996)*t-12))*z+(((((543456*t+113040)*t+8760)*t+300)*t+4))
private def map7_1 (t x y z : ℤ) : ℤ := (((((-3006720*t-569376)*t-40392)*t-1272)*t-15))*x+(((((-2177280*t-424224)*t-30888)*t-996)*t-12))*y+(((((2286144*t+471744)*t+36432)*t+1248)*t+16))*z+(((((482976*t+86976)*t+5808)*t+170)*t+2))
private def map7_2 (t x y z : ℤ) : ℤ := (((((-3157056*t-634176)*t-47736)*t-1596)*t-20))*y+(((((-3006720*t-569376)*t-40392)*t-1272)*t-15))*z+(((((1027296*t+200592)*t+14688)*t+478)*t+6))

private theorem coverParam (t : ℤ) (ht : 0≤t) (x y z : ℤ) (hxy : shiftedAbs y ≤ shiftedAbs x)
    (hyz : shiftedAbs z ≤ shiftedAbs y) : ∃ a b c : ℤ, 0<a ∧ 0<b ∧ 0<c ∧
    shift a^2+shift b^2+shift c^2=((2088*t^2+204*t+5)^2)^2*(shift x^2+shift y^2+shift z^2) := by
  rw [shiftedAbs_cases y,shiftedAbs_cases x] at hxy
  rw [shiftedAbs_cases z,shiftedAbs_cases y] at hyz
  by_cases hx : 0<x <;> by_cases hy : 0<y <;> by_cases hz : 0<z
  · simp only [if_pos hx, if_pos hy, if_pos hz] at hxy hyz
    have hU : 0 ≤ (6*x-1)-(6*y-1) := by omega
    have hV : 0 ≤ (6*y-1)-(6*z-1) := by omega
    have hW : 0 ≤ (6*z-1) := by omega
    refine ⟨(map0_0 t x y z),(map0_1 t x y z),(map0_2 t x y z),?_,?_,?_,?_⟩
    · apply row_positive _ _ _ (0) (0) (((((4359744*t+851904)*t+62496)*t+2040)*t+25)) _ hU hV hW (by positivity) (by positivity) (by positivity)
      unfold shift map0_0
      ring
    · apply row_positive _ _ _ (0) (((((4359744*t+851904)*t+62496)*t+2040)*t+25)) (((((4359744*t+851904)*t+62496)*t+2040)*t+25)) _ hU hV hW (by positivity) (by positivity) (by positivity)
      unfold shift map0_1
      ring
    · apply row_positive _ _ _ (((((4359744*t+851904)*t+62496)*t+2040)*t+25)) (((((4359744*t+851904)*t+62496)*t+2040)*t+25)) (((((4359744*t+851904)*t+62496)*t+2040)*t+25)) _ hU hV hW (by positivity) (by positivity) (by positivity)
      unfold shift map0_2
      ring
    · unfold shift map0_0 map0_1 map0_2
      ring
  · simp only [if_pos hx, if_pos hy, if_neg hz] at hxy hyz
    have hU : 0 ≤ (6*x-1)-(6*y-1) := by omega
    have hV : 0 ≤ (6*y-1)-(1-6*z) := by omega
    have hW : 0 ≤ (1-6*z) := by omega
    refine ⟨(map1_0 t x y z),(map1_1 t x y z),(map1_2 t x y z),?_,?_,?_,?_⟩
    · apply row_positive _ _ _ (0) (((((212544*t+91584)*t+10368)*t+456)*t+7)) (((((4567104*t+940032)*t+72144)*t+2448)*t+31)) _ hU hV hW (by positivity) (by positivity) (by positivity)
      unfold shift map1_0
      ring
    · apply row_positive _ _ _ (0) (((((4354560*t+848448)*t+61776)*t+1992)*t+24)) (((((4142016*t+756864)*t+51408)*t+1536)*t+17)) _ hU hV hW (by positivity) (by positivity) (by positivity)
      unfold shift map1_1
      ring
    · apply row_positive _ _ _ (((((4359744*t+851904)*t+62496)*t+2040)*t+25)) (((((4359744*t+851904)*t+62496)*t+2040)*t+25)) (((((4359744*t+851904)*t+62496)*t+2040)*t+25)) _ hU hV hW (by positivity) (by positivity) (by positivity)
      unfold shift map1_2
      ring
    · unfold shift map1_0 map1_1 map1_2
      ring
  · simp only [if_pos hx, if_neg hy, if_pos hz] at hxy hyz
    have hU : 0 ≤ (6*x-1)-(1-6*y) := by omega
    have hV : 0 ≤ (1-6*y)-(6*z-1) := by omega
    have hW : 0 ≤ (6*z-1) := by omega
    refine ⟨(map2_0 t x y z),(map2_1 t x y z),(map2_2 t x y z),?_,?_,?_,?_⟩
    · apply row_positive _ _ _ (0) (0) (((((4359744*t+851904)*t+62496)*t+2040)*t+25)) _ hU hV hW (by positivity) (by positivity) (by positivity)
      unfold shift map2_0
      ring
    · apply row_positive _ _ _ (((((212544*t+91584)*t+10368)*t+456)*t+7)) (((((4567104*t+940032)*t+72144)*t+2448)*t+31)) (((((4567104*t+940032)*t+72144)*t+2448)*t+31)) _ hU hV hW (by positivity) (by positivity) (by positivity)
      unfold shift map2_1
      ring
    · apply row_positive _ _ _ (((((4354560*t+848448)*t+61776)*t+1992)*t+24)) (((((4142016*t+756864)*t+51408)*t+1536)*t+17)) (((((4142016*t+756864)*t+51408)*t+1536)*t+17)) _ hU hV hW (by positivity) (by positivity) (by positivity)
      unfold shift map2_2
      ring
    · unfold shift map2_0 map2_1 map2_2
      ring
  · simp only [if_pos hx, if_neg hy, if_neg hz] at hxy hyz
    have hU : 0 ≤ (6*x-1)-(1-6*y) := by omega
    have hV : 0 ≤ (1-6*y)-(1-6*z) := by omega
    have hW : 0 ≤ (1-6*z) := by omega
    refine ⟨(map3_0 t x y z),(map3_1 t x y z),(map3_2 t x y z),?_,?_,?_,?_⟩
    · apply row_positive _ _ _ (0) (((((3157056*t+634176)*t+47736)*t+1596)*t+20)) (((((150336*t+64800)*t+7344)*t+324)*t+5)) _ hU hV hW (by positivity) (by positivity) (by positivity)
      unfold shift map3_0
      ring
    · apply row_positive _ _ _ (0) (((((3006720*t+569376)*t+40392)*t+1272)*t+15)) (((((6163776*t+1203552)*t+88128)*t+2868)*t+35)) _ hU hV hW (by positivity) (by positivity) (by positivity)
      unfold shift map3_1
      ring
    · apply row_positive _ _ _ (((((4359744*t+851904)*t+62496)*t+2040)*t+25)) (((((4359744*t+851904)*t+62496)*t+2040)*t+25)) (((((4359744*t+851904)*t+62496)*t+2040)*t+25)) _ hU hV hW (by positivity) (by positivity) (by positivity)
      unfold shift map3_2
      ring
    · unfold shift map3_0 map3_1 map3_2
      ring
  · simp only [if_neg hx, if_pos hy, if_pos hz] at hxy hyz
    have hU : 0 ≤ (1-6*x)-(6*y-1) := by omega
    have hV : 0 ≤ (6*y-1)-(6*z-1) := by omega
    have hW : 0 ≤ (6*z-1) := by omega
    refine ⟨(map4_0 t x y z),(map4_1 t x y z),(map4_2 t x y z),?_,?_,?_,?_⟩
    · apply row_positive _ _ _ (((((3157056*t+634176)*t+47736)*t+1596)*t+20)) (((((150336*t+64800)*t+7344)*t+324)*t+5)) (((((150336*t+64800)*t+7344)*t+324)*t+5)) _ hU hV hW (by positivity) (by positivity) (by positivity)
      unfold shift map4_0
      ring
    · apply row_positive _ _ _ (((((2177280*t+424224)*t+30888)*t+996)*t+12)) (((((4463424*t+895968)*t+67320)*t+2244)*t+28)) (((((7470144*t+1465344)*t+107712)*t+3516)*t+43)) _ hU hV hW (by positivity) (by positivity) (by positivity)
      unfold shift map4_1
      ring
    · apply row_positive _ _ _ (((((2073600*t+380160)*t+26064)*t+792)*t+9)) (((((4250880*t+804384)*t+56952)*t+1788)*t+21)) (((((1093824*t+170208)*t+9216)*t+192)*t+1)) _ hU hV hW (by positivity) (by positivity) (by positivity)
      unfold shift map4_2
      ring
    · unfold shift map4_0 map4_1 map4_2
      ring
  · simp only [if_neg hx, if_pos hy, if_neg hz] at hxy hyz
    have hU : 0 ≤ (1-6*x)-(6*y-1) := by omega
    have hV : 0 ≤ (6*y-1)-(1-6*z) := by omega
    have hW : 0 ≤ (1-6*z) := by omega
    refine ⟨(map5_0 t x y z),(map5_1 t x y z),(map5_2 t x y z),?_,?_,?_,?_⟩
    · apply row_positive _ _ _ (((((3157056*t+634176)*t+47736)*t+1596)*t+20)) (((((150336*t+64800)*t+7344)*t+324)*t+5)) (((((150336*t+64800)*t+7344)*t+324)*t+5)) _ hU hV hW (by positivity) (by positivity) (by positivity)
      unfold shift map5_0
      ring
    · apply row_positive _ _ _ (((((2177280*t+424224)*t+30888)*t+996)*t+12)) (((((4463424*t+895968)*t+67320)*t+2244)*t+28)) (((((1456704*t+326592)*t+26928)*t+972)*t+13)) _ hU hV hW (by positivity) (by positivity) (by positivity)
      unfold shift map5_1
      ring
    · apply row_positive _ _ _ (((((2073600*t+380160)*t+26064)*t+792)*t+9)) (((((4250880*t+804384)*t+56952)*t+1788)*t+21)) (((((7407936*t+1438560)*t+104688)*t+3384)*t+41)) _ hU hV hW (by positivity) (by positivity) (by positivity)
      unfold shift map5_2
      ring
    · unfold shift map5_0 map5_1 map5_2
      ring
  · simp only [if_neg hx, if_neg hy, if_pos hz] at hxy hyz
    have hU : 0 ≤ (1-6*x)-(1-6*y) := by omega
    have hV : 0 ≤ (1-6*y)-(6*z-1) := by omega
    have hW : 0 ≤ (6*z-1) := by omega
    refine ⟨(map6_0 t x y z),(map6_1 t x y z),(map6_2 t x y z),?_,?_,?_,?_⟩
    · apply row_positive _ _ _ (((((3157056*t+634176)*t+47736)*t+1596)*t+20)) (((((5230656*t+1014336)*t+73800)*t+2388)*t+29)) (((((3053376*t+590112)*t+42912)*t+1392)*t+17)) _ hU hV hW (by positivity) (by positivity) (by positivity)
      unfold shift map6_0
      ring
    · apply row_positive _ _ _ (((((3006720*t+569376)*t+40392)*t+1272)*t+15)) (((((829440*t+145152)*t+9504)*t+276)*t+3)) (((((3115584*t+616896)*t+45936)*t+1524)*t+19)) _ hU hV hW (by positivity) (by positivity) (by positivity)
      unfold shift map6_1
      ring
    · apply row_positive _ _ _ (0) (((((3157056*t+634176)*t+47736)*t+1596)*t+20)) (((((6163776*t+1203552)*t+88128)*t+2868)*t+35)) _ hU hV hW (by positivity) (by positivity) (by positivity)
      unfold shift map6_2
      ring
    · unfold shift map6_0 map6_1 map6_2
      ring
  · simp only [if_neg hx, if_neg hy, if_neg hz] at hxy hyz
    have hU : 0 ≤ (1-6*x)-(1-6*y) := by omega
    have hV : 0 ≤ (1-6*y)-(1-6*z) := by omega
    have hW : 0 ≤ (1-6*z) := by omega
    refine ⟨(map7_0 t x y z),(map7_1 t x y z),(map7_2 t x y z),?_,?_,?_,?_⟩
    · apply row_positive _ _ _ (((((3157056*t+634176)*t+47736)*t+1596)*t+20)) (((((1083456*t+254016)*t+21672)*t+804)*t+11)) (((((3260736*t+678240)*t+52560)*t+1800)*t+23)) _ hU hV hW (by positivity) (by positivity) (by positivity)
      unfold shift map7_0
      ring
    · apply row_positive _ _ _ (((((3006720*t+569376)*t+40392)*t+1272)*t+15)) (((((5184000*t+993600)*t+71280)*t+2268)*t+27)) (((((2897856*t+521856)*t+34848)*t+1020)*t+11)) _ hU hV hW (by positivity) (by positivity) (by positivity)
      unfold shift map7_1
      ring
    · apply row_positive _ _ _ (0) (((((3157056*t+634176)*t+47736)*t+1596)*t+20)) (((((6163776*t+1203552)*t+88128)*t+2868)*t+35)) _ hU hV hW (by positivity) (by positivity) (by positivity)
      unfold shift map7_2
      ring
    · unfold shift map7_0 map7_1 map7_2
      ring
private theorem convert_lift (d : ℕ) (hd : 8*((d^2-1)/8)+1=d^2)
    (cover : ∀ x y z : ℤ, shiftedAbs y ≤ shiftedAbs x → shiftedAbs z ≤ shiftedAbs y →
      ∃ a b c : ℤ, 0<a ∧ 0<b ∧ 0<c ∧
      shift a^2+shift b^2+shift c^2=(d:ℤ)^2*(shift x^2+shift y^2+shift z^2))
    (m : ℕ) : ∃ a b c : ℕ, 0<a ∧ 0<b ∧ 0<c ∧
      d^2*m+(d^2-1)/8 = pent a+pent b+pent c := by
  obtain ⟨x,y,z,hs⟩ := generalized m
  change shift x^2+shift y^2+shift z^2=24*(m:ℤ)+3 at hs
  obtain ⟨u,v,w,hwv,hvu,hsort⟩ := sort_three x y z
  obtain ⟨a,b,c,ha,hb,hc,hn⟩ := cover u v w hvu hwv
  rw [hsort,hs] at hn
  have hA : (a.toNat:ℤ)=a := Int.toNat_of_nonneg ha.le
  have hB : (b.toNat:ℤ)=b := Int.toNat_of_nonneg hb.le
  have hC : (c.toNat:ℤ)=c := Int.toNat_of_nonneg hc.le
  have pa := pent_square a.toNat
  have pb := pent_square b.toNat
  have pc := pent_square c.toNat
  rw [hA] at pa
  rw [hB] at pb
  rw [hC] at pc
  have hscale : (8:ℤ)*(((d^2-1)/8:ℕ):ℤ)+1=(d:ℤ)^2 := by exact_mod_cast hd
  have hnorm : (d:ℤ)^2*(24*(m:ℤ)+3)=24*((d:ℤ)^2*(m:ℤ)+(((d^2-1)/8:ℕ):ℤ))+3 := by
    linear_combination 3*hscale.symm
  have he : (d:ℤ)^2*(m:ℤ)+(((d^2-1)/8:ℕ):ℤ) =
      (pent a.toNat:ℤ)+(pent b.toNat:ℤ)+(pent c.toNat:ℤ) := by linarith only [hn,hnorm,pa,pb,pc]
  exact ⟨a.toNat,b.toNat,c.toNat,by omega,by omega,by omega,by exact_mod_cast he⟩
end PentagonalLifts

theorem OMA.solution : OMA.R_oeis_a003679_R3.H3 := by
  intro t m
  let c := 2088*t^2+204*t+5
  have hc : c = 2*(1044*t^2+102*t+2)+1 := by unfold c; ring
  have hfour : (c^2)^2 = 8*(2*(1044*t^2+102*t+2)^4 + 4*(1044*t^2+102*t+2)^3 +
      3*(1044*t^2+102*t+2)^2 + (1044*t^2+102*t+2))+1 := by rw [hc]; ring
  have hd : 8*(((c^2)^2-1)/8)+1 = (c^2)^2 := by omega
  have hcov : ∀ x y z : ℤ, PentagonalLifts.shiftedAbs y≤PentagonalLifts.shiftedAbs x →
      PentagonalLifts.shiftedAbs z≤PentagonalLifts.shiftedAbs y → ∃ a b q : ℤ,
      0<a ∧ 0<b ∧ 0<q ∧ PentagonalLifts.shift a^2+PentagonalLifts.shift b^2+PentagonalLifts.shift q^2=
      ((c^2:ℕ):ℤ)^2*(PentagonalLifts.shift x^2+PentagonalLifts.shift y^2+PentagonalLifts.shift z^2) := by
    unfold c
    push_cast
    exact PentagonalLifts.coverParam (t:ℤ) (by positivity)
  have hh := PentagonalLifts.convert_lift (c^2) hd hcov m
  rw [← pow_mul] at hh
  exact hh
