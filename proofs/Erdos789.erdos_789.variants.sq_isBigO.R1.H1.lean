import OMAReductions.R_Erdos789_erdos_789_variants_sq_isBigO_R1
import Mathlib

/-! Proof of Erdos789.erdos_789.variants.sq_isBigO.R1.H1.
Cancelling `T ∩ S` reduces general subset-sum separation to disjoint subset-sum separation,
and setting `m = Nat.sqrt (n / K)` yields `m ≤ subsetSumThreshold n` and `√n ≤ (2 * √K) * m`
for all `n ≥ max 2 K`. -/

open Filter

theorem OMA.solution : OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R1.H1 := by
  rintro ⟨K, hK, hA⟩
  have hsep : ∀ n : ℕ, 2 ≤ n → Erdos789.IsSubsetSumSeparatingCard n (Nat.sqrt (n / K)) := by
    intro n hn A hAcard
    obtain ⟨B, hBA, hKB, hdisj⟩ := hA A (by omega)
    refine ⟨B, hBA, ?_, ?_⟩
    · have h1 : Nat.sqrt (n / K) ^ 2 ≤ n / K := by
        simpa [sq] using Nat.sqrt_le (n / K)
      have h2 : K * Nat.sqrt (n / K) ^ 2 ≤ n := by
        have hdiv : K * (n / K) ≤ n := Nat.mul_div_le n K
        exact le_trans (Nat.mul_le_mul_left K h1) hdiv
      have h3 : K * Nat.sqrt (n / K) ^ 2 ≤ K * B.card ^ 2 := by omega
      have h4 : Nat.sqrt (n / K) ^ 2 ≤ B.card ^ 2 := Nat.le_of_mul_le_mul_left h3 hK
      nlinarith
    · intro T hTB S hSB _ _ hsum
      have hT_split : ∑ a ∈ T \ S, a + ∑ a ∈ T ∩ S, a = ∑ a ∈ T, a := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2), Finset.sdiff_union_inter]
      have hS_split : ∑ b ∈ S \ T, b + ∑ b ∈ S ∩ T, b = ∑ b ∈ S, b := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2), Finset.sdiff_union_inter]
      rw [Finset.inter_comm] at hS_split
      have hdiff_sum : ∑ a ∈ T \ S, a = ∑ b ∈ S \ T, b := by linarith
      have hdiff_card : (T \ S).card = (S \ T).card :=
        hdisj (T \ S) (Finset.sdiff_subset.trans hTB) (S \ T) (Finset.sdiff_subset.trans hSB)
          disjoint_sdiff_sdiff hdiff_sum
      have hTc : (T \ S).card + (T ∩ S).card = T.card := Finset.card_sdiff_add_card_inter T S
      have hSc : (S \ T).card + (S ∩ T).card = S.card := Finset.card_sdiff_add_card_inter S T
      rw [Finset.inter_comm] at hSc
      omega
  have hbdd : ∀ n : ℕ, BddAbove { m | Erdos789.IsSubsetSumSeparatingCard n m } := by
    intro n
    refine ⟨n, fun m hm => ?_⟩
    let A0 : Finset ℤ := (Finset.range n).image Int.ofNat
    have hA0 : A0.card = n := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => Int.ofNat.inj h), Finset.card_range]
    obtain ⟨B, hBA, hmB, _⟩ := hm A0 hA0
    exact le_trans hmB (le_trans (Finset.card_le_card hBA) (le_of_eq hA0))
  refine Asymptotics.IsBigO.of_bound (2 * Real.sqrt (K : ℝ)) ?_
  refine eventually_atTop.mpr ⟨max 2 K, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left 2 K) hn
  have hnK : K ≤ n := le_trans (le_max_right 2 K) hn
  set m := Nat.sqrt (n / K)
  have hm_le : m ≤ Erdos789.subsetSumThreshold n :=
    le_csSup (hbdd n) (hsep n hn2)
  have hm_pos : 1 ≤ m := by
    have hq : 1 ≤ n / K := (Nat.le_div_iff_mul_le hK).mpr (by omega)
    exact Nat.le_sqrt.mpr (by simpa using hq)
  have hlt : n / K < (m + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt (n / K)
  have hn_le_nat : n ≤ 4 * K * m ^ 2 := by
    have h1 : n / K + 1 ≤ (m + 1) ^ 2 := hlt
    have h2 : n < K * (n / K + 1) := by
      have := Nat.lt_div_mul_add hK (a := n)
      nlinarith
    have h3 : m + 1 ≤ 2 * m := by omega
    have h4 : (m + 1) ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left h3 2
    nlinarith
  have hn_le_real : (n : ℝ) ≤ (2 * Real.sqrt (K : ℝ) * (m : ℝ)) ^ 2 := by
    have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hsq : (2 * Real.sqrt (K : ℝ) * (m : ℝ)) ^ 2 = (4 * K * m ^ 2 : ℕ) := by
      push_cast
      rw [mul_pow, mul_pow, Real.sq_sqrt hK_nonneg]
      ring
    rw [hsq]
    exact_mod_cast hn_le_nat
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (K : ℝ) * (m : ℝ) := by
    have hrhs : 0 ≤ 2 * Real.sqrt (K : ℝ) * (m : ℝ) := by positivity
    calc Real.sqrt (n : ℝ)
        ≤ Real.sqrt ((2 * Real.sqrt (K : ℝ) * (m : ℝ)) ^ 2) := Real.sqrt_le_sqrt hn_le_real
      _ = 2 * Real.sqrt (K : ℝ) * (m : ℝ) := Real.sqrt_sq hrhs
  have hm_real : (m : ℝ) ≤ (Erdos789.subsetSumThreshold n : ℝ) := by exact_mod_cast hm_le
  have hC_nonneg : (0 : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := by positivity
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact le_trans hsqrt_le (mul_le_mul_of_nonneg_left hm_real hC_nonneg)
