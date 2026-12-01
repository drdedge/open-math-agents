import OMAReductions.R_oeis_a276835_R1
import Mathlib

namespace OMA_oeis_a276835_R1_H1

open OMA.S_oeis_a276835

private lemma H_one (m : ℕ) (hm : 1 ≤ m) : H m 1 = 1 := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp [H, step]
  | succ k hk ih =>
    simp only [H]
    rw [Function.update_of_ne (by omega)]
    exact ih

private lemma prod_g_eq_one {f : ℕ → ℚ} (hf1 : f 1 = 1) {q M : ℕ} (hq : q.Prime) :
    ∏ i ∈ Finset.Icc 1 M, g f q (i + 1) = 1 := by
  refine Finset.prod_eq_one fun i hi => ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  unfold g
  split_ifs with hdvd
  · rcases (Nat.dvd_prime hq).mp hdvd with h1 | hqeq
    · omega
    · rw [hqeq, Nat.div_self hq.pos, hf1]
  · rfl

end OMA_oeis_a276835_R1_H1

theorem OMA.solution : OMA.R_oeis_a276835_R1.H1 := by
  intro n hn hp hpm2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  unfold OMA.S_oeis_a276835.F OMA.S_oeis_a276835.H
  rw [Function.update_self]
  unfold OMA.S_oeis_a276835.step
  rw [if_neg (by omega)]
  have hf1 : OMA.S_oeis_a276835.H m 1 = 1 := OMA_oeis_a276835_R1_H1.H_one m hm1
  rw [OMA_oeis_a276835_R1_H1.prod_g_eq_one hf1 hpm2,
    OMA_oeis_a276835_R1_H1.prod_g_eq_one hf1 hp]
  simp
