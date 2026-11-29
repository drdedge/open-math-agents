import OMAReductions.R_oeis_a003679_R3
/- Binary norm embeddings contributed by the squarefree-regime worker. -/

namespace PentagonalBinary
open OMA.S_oeis_a003679

private theorem pent_square (a : ℕ) :
    24 * (pent a : ℤ) + 1 = (6*(a:ℤ)-1)^2 := by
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
  linear_combination 12 * hz


private lemma positive_index (x : ℤ) (hx : 0 ≤ x) (hm : x % 6 = 5) :
    ∃ k : ℕ, 0 < k ∧ 6*(k:ℤ)-1=x := by
  let t := (x+1)/6
  have ht : 0 < t := by dsimp [t]; omega
  refine ⟨t.toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg ht.le]
  dsimp [t]
  omega

private lemma finish (n : ℕ) (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hmx : x%6=5) (hmy : y%6=5)
    (h : x^2+x^2+y^2=24*(n:ℤ)+3) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ n=pent i+pent i+pent j := by
  obtain ⟨i,hi,ei⟩ := positive_index x hx hmx
  obtain ⟨j,hj,ej⟩ := positive_index y hy hmy
  have h₁ := pent_square i
  have h₂ := pent_square j
  rw [ei] at h₁
  rw [ej] at h₂
  refine ⟨i,j,hi,hj,?_⟩
  exact_mod_cast (show (n:ℤ) = (pent i:ℤ)+(pent i:ℤ)+(pent j:ℤ) by linarith)

private lemma parity_table : ∀ x y : ZMod 8, x^2+2*y^2=1 →
    x.val%2=1 ∧ y.val%2=0 := by decide +kernel

private lemma three_table : ∀ x y : ZMod 3, x^2+2*y^2≠0 →
    (x.val=0 ∧ y.val≠0) ∨ (x.val≠0 ∧ y.val=0) := by decide +kernel

/-- Squarefree values of 8n+1 divisible by 969 can occur in this binary norm family.
The four congruence classes each use two orthogonal embeddings, with overlapping
angular ranges. Two coordinates agree, so only two pentagonal indices are needed. -/
theorem binary969 (n a b : ℕ) (hn : 8*n+1 = 969*(a^2+2*b^2)) (h3 : ¬3 ∣ a^2+2*b^2) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n=pent x+pent x+pent y := by
  have h8 := congrArg (fun k : ℕ => (k : ZMod 8)) hn
  push_cast at h8
  rw [show (8:ZMod 8)=0 by decide, show (969:ZMod 8)=1 by decide] at h8
  have hpar := parity_table (a:ZMod 8) (b:ZMod 8) (by simpa using h8.symm)
  simp only [ZMod.val_natCast] at hpar
  have hmod : (a:ZMod 3)^2+2*(b:ZMod 3)^2≠0 := by
    intro h
    apply h3
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    exact h
  have hthree := three_table (a:ZMod 3) (b:ZMod 3) hmod
  simp only [ZMod.val_natCast] at hthree
  have cases : ((a:ℤ)%6=1 ∧ (b:ℤ)%6=0) ∨ ((a:ℤ)%6=3 ∧ (b:ℤ)%6=2) ∨
      ((a:ℤ)%6=3 ∧ (b:ℤ)%6=4) ∨ ((a:ℤ)%6=5 ∧ (b:ℤ)%6=0) := by omega
  have hz : 8*(n:ℤ)+1=969*((a:ℤ)^2+2*(b:ℤ)^2) := by exact_mod_cast hn
  rcases cases with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
  · by_cases angle : 35*(b:ℤ) ≤ 29*(a:ℤ)
    · apply finish n (29*(a:ℤ)+(-35)*(b:ℤ)) (35*(a:ℤ)+58*(b:ℤ))
      · linarith [Int.natCast_nonneg a,Int.natCast_nonneg b]
      · linarith [Int.natCast_nonneg a,Int.natCast_nonneg b]
      · omega
      · omega
      · linear_combination -3*hz
    · apply finish n (-7*(a:ℤ)+(53)*(b:ℤ)) (53*(a:ℤ)+14*(b:ℤ))
      · linarith [Int.natCast_nonneg a,Int.natCast_nonneg b]
      · linarith [Int.natCast_nonneg a,Int.natCast_nonneg b]
      · omega
      · omega
      · linear_combination -3*hz
  · by_cases angle : 35*(b:ℤ) ≤ 29*(a:ℤ)
    · apply finish n (29*(a:ℤ)+(-35)*(b:ℤ)) (35*(a:ℤ)+58*(b:ℤ))
      · linarith [Int.natCast_nonneg a,Int.natCast_nonneg b]
      · linarith [Int.natCast_nonneg a,Int.natCast_nonneg b]
      · omega
      · omega
      · linear_combination -3*hz
    · apply finish n (-23*(a:ℤ)+(43)*(b:ℤ)) (43*(a:ℤ)+46*(b:ℤ))
      · linarith [Int.natCast_nonneg a,Int.natCast_nonneg b]
      · linarith [Int.natCast_nonneg a,Int.natCast_nonneg b]
      · omega
      · omega
      · linear_combination -3*hz
  · by_cases angle : 13*(b:ℤ) ≤ 37*(a:ℤ)
    · apply finish n (37*(a:ℤ)+(-13)*(b:ℤ)) (13*(a:ℤ)+74*(b:ℤ))
      · linarith [Int.natCast_nonneg a,Int.natCast_nonneg b]
      · linarith [Int.natCast_nonneg a,Int.natCast_nonneg b]
      · omega
      · omega
      · linear_combination -3*hz
    · apply finish n (-7*(a:ℤ)+(53)*(b:ℤ)) (53*(a:ℤ)+14*(b:ℤ))
      · linarith [Int.natCast_nonneg a,Int.natCast_nonneg b]
      · linarith [Int.natCast_nonneg a,Int.natCast_nonneg b]
      · omega
      · omega
      · linear_combination -3*hz
  · by_cases angle : 13*(b:ℤ) ≤ 37*(a:ℤ)
    · apply finish n (37*(a:ℤ)+(-13)*(b:ℤ)) (13*(a:ℤ)+74*(b:ℤ))
      · linarith [Int.natCast_nonneg a,Int.natCast_nonneg b]
      · linarith [Int.natCast_nonneg a,Int.natCast_nonneg b]
      · omega
      · omega
      · linear_combination -3*hz
    · apply finish n (-23*(a:ℤ)+(43)*(b:ℤ)) (43*(a:ℤ)+46*(b:ℤ))
      · linarith [Int.natCast_nonneg a,Int.natCast_nonneg b]
      · linarith [Int.natCast_nonneg a,Int.natCast_nonneg b]
      · omega
      · omega
      · linear_combination -3*hz

/-- The binary norm with unit multiplier also covers a sector, including prime
norms. The two alternatives exchange the signs on the second basis vector. -/
theorem binarySector (n a b : ℕ) (hn : 8*n+1=a^2+2*b^2)
    (h : ((a:ℤ)+b)%6=5 ∧ 2*b ≤ a ∨ ((a:ℤ)-b)%6=5 ∧ b ≤ a)
    (hb : Even b) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n=pent x+pent x+pent y := by
  have hz : 8*(n:ℤ)+1=(a:ℤ)^2+2*(b:ℤ)^2 := by exact_mod_cast hn
  obtain ⟨t,ht⟩ := hb
  have he : (b:ℤ) = (t:ℤ)+t := by exact_mod_cast ht
  rcases h with ⟨hm,hle⟩ | ⟨hm,hle⟩
  · apply finish n ((a:ℤ)+b) ((a:ℤ)-2*b)
    · positivity
    · omega
    · exact hm
    · omega
    · linear_combination -3*hz
  · apply finish n ((a:ℤ)-b) ((a:ℤ)+2*b)
    · omega
    · positivity
    · exact hm
    · omega
    · linear_combination -3*hz

theorem example43115 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 43115=pent x+pent x+pent y :=
  binarySector 43115 489 230 (by decide) (by decide) (by decide)

end PentagonalBinary

theorem OMA.solution : OMA.R_oeis_a003679_R3.H4 := by
  intro n a b h
  rcases h with ⟨hn,h3⟩ | ⟨hn,hb,hangle⟩
  · exact PentagonalBinary.binary969 n a b hn h3
  · exact PentagonalBinary.binarySector n a b hn hangle hb
