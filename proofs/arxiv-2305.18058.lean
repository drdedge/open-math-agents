import OMAStatements.S_arxiv_2305_18058
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

open Finset

namespace Proof_arxiv_2305_18058

lemma sum_range_choose_even_lt (g : ℕ) (hg : 1 ≤ g) :
    2 * ∑ k ∈ range g, (2 * g).choose k + (2 * g).choose g = 4 ^ g := by
  have htot := Nat.sum_range_choose (2 * g)
  have hsplit : ∑ k ∈ range (2 * g + 1), (2 * g).choose k =
      (∑ k ∈ range g, (2 * g).choose k) + (2 * g).choose g +
        ∑ u ∈ range g, (2 * g).choose (g + 1 + u) := by
    have h2g : 2 * g + 1 = g + 1 + g := by omega
    rw [h2g, sum_range_add, sum_range_succ]
  have hrefl : ∑ u ∈ range g, (2 * g).choose (g + 1 + u) = ∑ k ∈ range g, (2 * g).choose k := by
    calc ∑ u ∈ range g, (2 * g).choose (g + 1 + u)
        = ∑ k ∈ range g, (2 * g).choose (g + 1 + (g - 1 - k)) :=
          (sum_range_reflect (fun u => (2 * g).choose (g + 1 + u)) g).symm
      _ = ∑ k ∈ range g, (2 * g).choose (2 * g - k) := by
          refine sum_congr rfl fun k hk => ?_
          have hk' : k < g := mem_range.mp hk
          congr 1; omega
      _ = ∑ k ∈ range g, (2 * g).choose k := by
          refine sum_congr rfl fun k hk => ?_
          have hk' : k < g := mem_range.mp hk
          exact Nat.choose_symm (by omega)
  have hpow : 2 ^ (2 * g) = 4 ^ g := by
    rw [pow_mul]; norm_num
  omega

lemma two_mul_choose_half_odd (m : ℕ) :
    2 * (2 * m + 1).choose m = (2 * m + 2).choose (m + 1) := by
  have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := Nat.choose_symm_half m
  rw [Nat.choose_succ_succ', hsymm]
  ring

lemma sum_mul_choose_odd (g : ℕ) (hg : 1 ≤ g) :
    2 * (∑ t ∈ range (g + 1), (t : ℤ) * ((2 * g + 1).choose t : ℤ)) =
      ((2 * g + 1 : ℕ) : ℤ) * ((4 : ℤ) ^ g - ((2 * g).choose g : ℤ)) := by
  have hnat : ∑ t ∈ range (g + 1), t * (2 * g + 1).choose t =
      (2 * g + 1) * ∑ k ∈ range g, (2 * g).choose k := by
    rw [sum_range_succ']
    simp only [zero_mul, add_zero]
    rw [Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have h := (Nat.add_one_mul_choose_eq (2 * g) k).symm
    linarith
  have hev : (2 : ℤ) * ((∑ k ∈ range g, (2 * g).choose k : ℕ) : ℤ) + ((2 * g).choose g : ℤ) =
      (4 : ℤ) ^ g := by
    exact_mod_cast sum_range_choose_even_lt g hg
  have hn : (∑ t ∈ range (g + 1), (t : ℤ) * ((2 * g + 1).choose t : ℤ)) =
      ((2 * g + 1 : ℕ) : ℤ) * ((∑ k ∈ range g, (2 * g).choose k : ℕ) : ℤ) := by
    exact_mod_cast hnat
  rw [hn]
  linear_combination ((2 * g + 1 : ℕ) : ℤ) * hev

lemma sum_mul_sub_one_choose_odd (g : ℕ) (hg : 1 ≤ g) :
    2 * (∑ t ∈ range (g + 1), ((t * (t - 1) : ℕ) : ℤ) * ((2 * g + 1).choose t : ℤ)) =
      ((g : ℤ) * ((2 * g + 1 : ℕ) : ℤ)) * ((4 : ℤ) ^ g - 2 * ((2 * g).choose g : ℤ)) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0) with ⟨m, rfl⟩
  have hnat : ∑ t ∈ range (m + 2), (t * (t - 1)) * (2 * (m + 1) + 1).choose t =
      (2 * (m + 1) + 1) * (2 * (m + 1)) * ∑ k ∈ range m, (2 * m + 1).choose k := by
    rw [sum_range_succ']
    simp only [zero_mul, add_zero]
    rw [sum_range_succ']
    simp only [Nat.sub_self, mul_zero, zero_mul, add_zero]
    rw [Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have h1 := (Nat.add_one_mul_choose_eq (2 * m + 2) (k + 1)).symm
    have h2 := (Nat.add_one_mul_choose_eq (2 * m + 1) k).symm
    have hm1 : 2 * (m + 1) + 1 = 2 * m + 2 + 1 := by omega
    have hm2 : 2 * m + 2 = 2 * m + 1 + 1 := by omega
    rw [hm1, hm2]
    have hsub : (k + 2) - 1 = k + 1 := by omega
    rw [hsub]
    calc (k + 2) * (k + 1) * (2 * m + 2 + 1).choose (k + 2)
        = (k + 1) * ((2 * m + 2 + 1).choose (k + 1 + 1) * (k + 1 + 1)) := by ring
      _ = (k + 1) * ((2 * m + 2 + 1) * (2 * m + 2).choose (k + 1)) := by rw [← h1]
      _ = (2 * m + 2 + 1) * ((2 * m + 1 + 1).choose (k + 1) * (k + 1)) := by rw [hm2]; ring
      _ = (2 * m + 2 + 1) * ((2 * m + 1 + 1) * (2 * m + 1).choose k) := by rw [← h2]
      _ = (2 * m + 2 + 1) * (2 * (m + 1)) * (2 * m + 1).choose k := by ring
  have hhalf : ∑ k ∈ range (m + 1), (2 * m + 1).choose k = 4 ^ m :=
    Nat.sum_range_choose_halfway m
  have hsplit : ∑ k ∈ range m, (2 * m + 1).choose k + (2 * m + 1).choose m = 4 ^ m := by
    rwa [sum_range_succ] at hhalf
  have h2m : 2 * (2 * m + 1).choose m = (2 * (m + 1)).choose (m + 1) := by
    have h := two_mul_choose_half_odd m
    have heq : 2 * m + 2 = 2 * (m + 1) := by omega
    rwa [← heq]
  have hT2 : (4 : ℤ) * ((∑ k ∈ range m, (2 * m + 1).choose k : ℕ) : ℤ) =
      (4 : ℤ) ^ (m + 1) - 2 * ((2 * (m + 1)).choose (m + 1) : ℤ) := by
    have hsp : ((∑ k ∈ range m, (2 * m + 1).choose k : ℕ) : ℤ) + ((2 * m + 1).choose m : ℤ) =
        (4 : ℤ) ^ m := by exact_mod_cast hsplit
    have h2 : 2 * ((2 * m + 1).choose m : ℤ) = ((2 * (m + 1)).choose (m + 1) : ℤ) := by
      exact_mod_cast h2m
    have hpow : (4 : ℤ) ^ (m + 1) = 4 * (4 : ℤ) ^ m := by ring
    linarith
  have hn : (∑ t ∈ range (m + 2), ((t * (t - 1) : ℕ) : ℤ) * ((2 * (m + 1) + 1).choose t : ℤ)) =
      ((2 * (m + 1) + 1 : ℕ) : ℤ) * (2 * ((m + 1 : ℕ) : ℤ)) *
        ((∑ k ∈ range m, (2 * m + 1).choose k : ℕ) : ℤ) := by
    exact_mod_cast hnat
  rw [hn]
  have hgoal : (2 : ℤ) * (((2 * (m + 1) + 1 : ℕ) : ℤ) * (2 * ((m + 1 : ℕ) : ℤ)) *
      ((∑ k ∈ range m, (2 * m + 1).choose k : ℕ) : ℤ)) =
      ((m + 1 : ℕ) : ℤ) * ((2 * (m + 1) + 1 : ℕ) : ℤ) *
        (4 * ((∑ k ∈ range m, (2 * m + 1).choose k : ℕ) : ℤ)) := by ring
  rw [hgoal, hT2]

end Proof_arxiv_2305_18058

open Proof_arxiv_2305_18058

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_18058.main := by
  intro g hg
  have hext : ∑ t ∈ range g, (g + 1 - t).choose 2 * (2 * g + 1).choose t =
      ∑ t ∈ range (g + 1), (g + 1 - t).choose 2 * (2 * g + 1).choose t := by
    rw [sum_range_succ]
    simp
  rw [hext]
  have hterm : ∀ t ∈ range (g + 1),
      (2 : ℤ) * ((g + 1 - t).choose 2 : ℤ) * ((2 * g + 1).choose t : ℤ) =
        (((t * (t - 1) : ℕ) : ℤ) * ((2 * g + 1).choose t : ℤ)) -
          2 * (g : ℤ) * ((t : ℤ) * ((2 * g + 1).choose t : ℤ)) +
          (g : ℤ) * ((g : ℤ) + 1) * ((2 * g + 1).choose t : ℤ) := by
    intro t ht
    have htg : t ≤ g := Nat.lt_succ_iff.mp (mem_range.mp ht)
    have hch : 2 * (g + 1 - t).choose 2 = (g + 1 - t) * (g - t) := by
      have hc := Nat.choose_two_right (g + 1 - t)
      have hdiv : 2 ∣ (g + 1 - t) * (g + 1 - t - 1) := by
        rcases Nat.even_or_odd (g + 1 - t) with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨k * (g + 1 - t - 1), by rw [hk]; ring⟩
        · have hsub : g + 1 - t - 1 = 2 * k := by omega
          exact ⟨(g + 1 - t) * k, by rw [hsub]; ring⟩
      have hmul := Nat.mul_div_cancel' hdiv
      rw [hc, hmul]
      congr 1; omega
    have hz : (2 : ℤ) * ((g + 1 - t).choose 2 : ℕ) =
        ((g + 1 - t : ℕ) : ℤ) * ((g - t : ℕ) : ℤ) := by
      exact_mod_cast hch
    have h1 : ((g + 1 - t : ℕ) : ℤ) = (g : ℤ) + 1 - t := by omega
    have h2 : ((g - t : ℕ) : ℤ) = (g : ℤ) - t := by omega
    have h3 : ((t * (t - 1) : ℕ) : ℤ) = (t : ℤ) * ((t : ℤ) - 1) := by
      cases t with
      | zero => simp
      | succ k => simp
    have h2coeff : (2 : ℤ) * ((g + 1 - t).choose 2 : ℤ) =
        ((t * (t - 1) : ℕ) : ℤ) - 2 * (g : ℤ) * (t : ℤ) + (g : ℤ) * ((g : ℤ) + 1) := by
      rw [hz, h1, h2, h3]; ring
    rw [h2coeff]; ring
  have hsum_z : (2 : ℤ) * ((∑ t ∈ range (g + 1), (g + 1 - t).choose 2 * (2 * g + 1).choose t : ℕ) : ℤ) =
      (∑ t ∈ range (g + 1), ((t * (t - 1) : ℕ) : ℤ) * ((2 * g + 1).choose t : ℤ)) -
        2 * (g : ℤ) * (∑ t ∈ range (g + 1), (t : ℤ) * ((2 * g + 1).choose t : ℤ)) +
        (g : ℤ) * ((g : ℤ) + 1) * (∑ t ∈ range (g + 1), ((2 * g + 1).choose t : ℤ)) := by
    rw [Nat.cast_sum, mul_sum]
    have hsplit : (∑ t ∈ range (g + 1), (2 : ℤ) * (((g + 1 - t).choose 2 * (2 * g + 1).choose t : ℕ) : ℤ)) =
        ∑ t ∈ range (g + 1),
          ((((t * (t - 1) : ℕ) : ℤ) * ((2 * g + 1).choose t : ℤ)) -
            2 * (g : ℤ) * ((t : ℤ) * ((2 * g + 1).choose t : ℤ)) +
            (g : ℤ) * ((g : ℤ) + 1) * ((2 * g + 1).choose t : ℤ)) := by
      refine sum_congr rfl fun t ht => ?_
      rw [Nat.cast_mul, ← mul_assoc]
      exact hterm t ht
    rw [hsplit]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  have hS0 : (∑ t ∈ range (g + 1), ((2 * g + 1).choose t : ℤ)) = (4 : ℤ) ^ g := by
    exact_mod_cast Nat.sum_range_choose_halfway g
  have hS1 := sum_mul_choose_odd g hg
  have hS2 := sum_mul_sub_one_choose_odd g hg
  push_cast at hsum_z hS1 hS2
  have h4pow : (4 : ℤ) ^ g = 4 * (4 : ℤ) ^ (g - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hg]
  have hcomb : (4 : ℤ) * ((∑ t ∈ range (g + 1), (g + 1 - t).choose 2 * (2 * g + 1).choose t : ℕ) : ℤ) =
      (4 : ℤ) * ((g : ℤ) * (4 : ℤ) ^ (g - 1)) := by
    push_cast
    linear_combination 2 * hsum_z + hS2 - 2 * (g : ℤ) * hS1 +
      (2 * (g : ℤ) * ((g : ℤ) + 1)) * hS0 + (g : ℤ) * h4pow
  have heq_z : ((∑ t ∈ range (g + 1), (g + 1 - t).choose 2 * (2 * g + 1).choose t : ℕ) : ℤ) =
      ((g * 4 ^ (g - 1) : ℕ) : ℤ) := by
    simpa [Nat.cast_mul, Nat.cast_pow] using mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) hcomb
  exact Int.ofNat.inj heq_z
