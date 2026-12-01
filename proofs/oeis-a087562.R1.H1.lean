import OMAReductions.R_oeis_a087562_R1
import Mathlib

namespace OMA_oeis_a087562_R1_H1

open OMA.S_oeis_a087562

private lemma stageEnd_mono : Monotone stageEnd := by
  refine monotone_nat_of_le_succ fun n => ?_
  simp only [stageEnd]
  omega

private lemma stageEnd_one : stageEnd 1 = 3 := by
  have h1 : nextDiff 2 1 = 1 := by
    unfold nextDiff
    apply le_antisymm
    · refine Nat.sInf_le ?_
      refine ⟨by omega, fun k hk1 hk2 => ?_⟩
      have hk : k = 1 := by omega
      subst hk; norm_num
    · refine le_csInf ⟨1, by omega, fun k hk1 hk2 => ?_⟩ ?_
      · have hk : k = 1 := by omega
        subst hk; norm_num
      · intro d hd
        exact hd.1
  simp [stageEnd, h1]

private lemma stageEnd_two_ge : 5 < stageEnd 2 := by
  have h2 : 2 ≤ nextDiff 3 2 := by
    unfold nextDiff
    refine le_csInf ?_ ?_
    · refine ⟨2, by omega, fun k hk1 hk2 => ?_⟩
      have : k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl <;> norm_num
    · intro d hd
      by_contra hlt
      have hd1 : d = 1 := by have := hd.1; omega
      subst hd1
      have h4 := hd.2 1 (by omega) (by omega)
      norm_num at h4
  have hse : stageEnd 2 = stageEnd 1 + 2 * nextDiff (stageEnd 1) 2 := rfl
  rw [hse, stageEnd_one]
  omega

private lemma prime_dvd_of_ap {p n d r : ℕ} (hr : r.Prime) (hrp : r < p) (hrn : r ≤ n)
    (hd : 0 < d) (hap : ∀ k : ℕ, 1 ≤ k → k ≤ n → (p + k * d).Prime) : r ∣ d := by
  by_contra hndvd
  haveI : Fact r.Prime := ⟨hr⟩
  have hd_ne : (d : ZMod r) ≠ 0 := by
    intro h0
    exact hndvd ((ZMod.natCast_eq_zero_iff d r).mp h0)
  let x : ZMod r := -(p : ZMod r) * (d : ZMod r)⁻¹
  let k : ℕ := if x.val = 0 then r else x.val
  have hk_ge : 1 ≤ k := by
    dsimp only [k]
    split_ifs with hx
    · exact hr.one_lt.le
    · omega
  have hk_le : k ≤ r := by
    dsimp only [k]
    split_ifs with hx
    · exact le_rfl
    · exact le_of_lt (ZMod.val_lt x)
  have hk_cast : (k : ZMod r) = x := by
    dsimp only [k]
    split_ifs with hx
    · simp only [ZMod.natCast_self]
      have : x = (x.val : ZMod r) := (ZMod.natCast_zmod_val x).symm
      rw [this, hx]; simp
    · exact ZMod.natCast_zmod_val x
  have hzero : ((p + k * d : ℕ) : ZMod r) = 0 := by
    push_cast
    rw [hk_cast]
    dsimp only [x]
    rw [neg_mul, neg_mul, mul_assoc, inv_mul_cancel₀ hd_ne, mul_one, add_neg_cancel]
  have hdvd : r ∣ p + k * d := (ZMod.natCast_eq_zero_iff (p + k * d) r).mp hzero
  have hpr : (p + k * d).Prime := hap k hk_ge (le_trans hk_le hrn)
  rcases hpr.eq_one_or_self_of_dvd r hdvd with h1 | hEq
  · exact hr.ne_one h1
  · nlinarith

end OMA_oeis_a087562_R1_H1

theorem OMA.solution : OMA.R_oeis_a087562_R1.H1 := by
  intro n hn
  unfold OMA.S_oeis_a087562.stageDiff OMA.S_oeis_a087562.nextDiff
  set p := OMA.S_oeis_a087562.stageEnd (n - 1)
  set S : Set ℕ := {d : ℕ | 0 < d ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → (p + k * d).Prime}
  by_cases hne : S.Nonempty
  · have hmem : sInf S ∈ S := Nat.sInf_mem hne
    have hp : 5 < p := lt_of_lt_of_le OMA_oeis_a087562_R1_H1.stageEnd_two_ge
      (OMA_oeis_a087562_R1_H1.stageEnd_mono (by omega))
    have h2 : 2 ∣ sInf S := OMA_oeis_a087562_R1_H1.prime_dvd_of_ap
      (by norm_num) (by omega) (by omega) hmem.1 hmem.2
    have h3 : 3 ∣ sInf S := OMA_oeis_a087562_R1_H1.prime_dvd_of_ap
      (by norm_num) (by omega) (by omega) hmem.1 hmem.2
    have h5 : 5 ∣ sInf S := OMA_oeis_a087562_R1_H1.prime_dvd_of_ap
      (by norm_num) (by omega) (by omega) hmem.1 hmem.2
    omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty]
    exact dvd_zero 30
