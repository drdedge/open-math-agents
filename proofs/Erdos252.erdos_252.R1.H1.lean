import OMAReductions.R_Erdos252_erdos_252_R1
import Mathlib

open Erdos252
open scoped Nat ArithmeticFunction.sigma

namespace OMA_Erdos252_R1_H1

private lemma sigma_le_pow (k n : ℕ) : σ k n ≤ n ^ (k + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ArithmeticFunction.sigma_apply]
  · rw [ArithmeticFunction.sigma_apply]
    calc ∑ d ∈ n.divisors, d ^ k
        ≤ ∑ _d ∈ n.divisors, n ^ k := Finset.sum_le_sum fun d hd =>
            Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hd)) k
      _ = n.divisors.card * n ^ k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ n * n ^ k := Nat.mul_le_mul_right _ (by
            have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd =>
              Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (Nat.pos_of_ne_zero hn),
                Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hd)⟩
            calc n.divisors.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
              _ = n := by simp)
      _ = n ^ (k + 1) := by rw [pow_succ']

private lemma summable_sigma_div_factorial (k : ℕ) :
    Summable (fun n : ℕ => (σ k n : ℝ) / (n ! : ℝ)) := by
  refine Summable.of_nonneg_of_le
    (fun n => by positivity)
    (fun n => ?_)
    (Real.summable_pow_div_factorial ((2 : ℝ) ^ (k + 1)))
  gcongr
  have h1 : (σ k n : ℝ) ≤ (n : ℝ) ^ (k + 1) := by exact_mod_cast sigma_le_pow k n
  have h2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
  calc (σ k n : ℝ) ≤ (n : ℝ) ^ (k + 1) := h1
    _ ≤ ((2 : ℝ) ^ n) ^ (k + 1) := pow_le_pow_left₀ (Nat.cast_nonneg n) h2 (k + 1)
    _ = ((2 : ℝ) ^ (k + 1)) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]

end OMA_Erdos252_R1_H1

theorem OMA.solution : OMA.R_Erdos252_erdos_252_R1.H1 := by
  intro htail k hk
  rw [Irrational]
  rintro ⟨q, hq⟩
  obtain ⟨N, hqN, hnotint⟩ := htail k hk q.den q.pos
  have hsum := OMA_Erdos252_R1_H1.summable_sigma_div_factorial k
  have hsplit := hsum.sum_add_tsum_nat_add (N + 1)
  change (∑ i ∈ Finset.range (N + 1), (σ k i : ℝ) / (i ! : ℝ)) +
      (∑' m : ℕ, (σ k (m + (N + 1)) : ℝ) / ((m + (N + 1)) ! : ℝ)) =
      erdos_252_sum k at hsplit
  have hmul : ((N ! : ℕ) : ℝ) * (∑ i ∈ Finset.range (N + 1), (σ k i : ℝ) / (i ! : ℝ)) +
      ((N ! : ℕ) : ℝ) * (∑' m : ℕ, (σ k (m + (N + 1)) : ℝ) / ((m + (N + 1)) ! : ℝ)) =
      ((N ! : ℕ) : ℝ) * (q : ℝ) := by
    rw [← mul_add, hsplit, hq]
  -- Left term is an integer
  have hprefix_int : ∃ P : ℕ,
      ((N ! : ℕ) : ℝ) * (∑ i ∈ Finset.range (N + 1), (σ k i : ℝ) / (i ! : ℝ)) = (P : ℝ) := by
    refine ⟨∑ i ∈ Finset.range (N + 1), (N ! / i !) * σ k i, ?_⟩
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hdvd : i ! ∣ N ! := Nat.factorial_dvd_factorial hiN
    have hpos : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    rw [Nat.cast_mul, Nat.cast_div hdvd hpos]
    ring
  -- RHS is an integer
  have hrhs_int : ∃ R : ℤ, ((N ! : ℕ) : ℝ) * (q : ℝ) = (R : ℝ) := by
    have hdvd : q.den ∣ N ! := Nat.dvd_factorial q.pos hqN
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨(c : ℤ) * q.num, ?_⟩
    have hq_eq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
    have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    rw [hq_eq, hc]
    push_cast
    field_simp [hden_ne]
  -- Tail term matches hnotint
  have htail_eq : ((N ! : ℕ) : ℝ) * (∑' m : ℕ, (σ k (m + (N + 1)) : ℝ) / ((m + (N + 1)) ! : ℝ)) =
      ∑' m : ℕ, ((N ! * ∑ d ∈ (N + 1 + m).divisors, d ^ k : ℕ) : ℝ) / ((N + 1 + m) ! : ℝ) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [add_comm m (N + 1), ArithmeticFunction.sigma_apply]
    push_cast
    ring
  obtain ⟨P, hP⟩ := hprefix_int
  obtain ⟨R, hR⟩ := hrhs_int
  apply hnotint (R - (P : ℤ))
  rw [← htail_eq]
  push_cast
  linarith
