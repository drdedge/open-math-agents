import OMAStatements.S_arxiv_2104_07492
import Mathlib.Tactic

namespace Proof_arxiv_2104_07492

end Proof_arxiv_2104_07492

open Proof_arxiv_2104_07492 OMA.S_arxiv_2104_07492

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_07492.main := by
  intro ι eigen q n a₀ a heigen hanti ⟨c, C, hc_pos, hcomp⟩
  let ε : ℝ := c / (2 * ((n : ℝ) + 1))
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hε_pos : 0 < ε := by positivity
  let noise : Fin (n + 1) → ι → ℝ := fun i k => Real.sqrt (ε * eigen k ^ a i)
  let q₀ : ι → ℝ := fun k => Real.sqrt ((q k) ^ 2 - ∑ i : Fin (n + 1), (noise i k) ^ 2)
  have hnoise_sq : ∀ i k, (noise i k) ^ 2 = ε * eigen k ^ a i := by
    intro i k
    have he_pos : 0 < eigen k := by linarith [heigen k]
    have hrp : 0 ≤ eigen k ^ a i := (Real.rpow_pos_of_pos he_pos (a i)).le
    exact Real.sq_sqrt (mul_nonneg hε_pos.le hrp)
  have hsum_le : ∀ k, (∑ i : Fin (n + 1), (noise i k) ^ 2) ≤ (c / 2) * eigen k ^ a₀ := by
    intro k
    have hterm : ∀ i : Fin (n + 1), (noise i k) ^ 2 ≤ ε * eigen k ^ a₀ := by
      intro i
      rw [hnoise_sq i k]
      have hlt : a i < a₀ := by
        simpa [Fin.cons_zero, Fin.cons_succ] using hanti (Fin.succ_pos i)
      have hrp : eigen k ^ a i ≤ eigen k ^ a₀ :=
        Real.rpow_le_rpow_of_exponent_le (heigen k) hlt.le
      exact mul_le_mul_of_nonneg_left hrp hε_pos.le
    calc (∑ i : Fin (n + 1), (noise i k) ^ 2)
        ≤ ∑ _i : Fin (n + 1), (ε * eigen k ^ a₀) := Finset.sum_le_sum fun i _ => hterm i
      _ = ((n + 1 : ℕ) : ℝ) * (ε * eigen k ^ a₀) := by simp
      _ = (c / 2) * eigen k ^ a₀ := by
          dsimp [ε]
          push_cast
          field_simp
  have hq₀_nonneg : ∀ k, (c / 2) * eigen k ^ a₀ ≤ (q k) ^ 2 - ∑ i : Fin (n + 1), (noise i k) ^ 2 := by
    intro k
    have hlow := (hcomp k).1
    have hs := hsum_le k
    linarith
  have hq₀_sq : ∀ k, (q₀ k) ^ 2 = (q k) ^ 2 - ∑ i : Fin (n + 1), (noise i k) ^ 2 := by
    intro k
    have he_pos : 0 < eigen k := by linarith [heigen k]
    have hrp : 0 ≤ eigen k ^ a₀ := (Real.rpow_pos_of_pos he_pos a₀).le
    have hnn : 0 ≤ (q k) ^ 2 - ∑ i : Fin (n + 1), (noise i k) ^ 2 :=
      le_trans (mul_nonneg (by positivity) hrp) (hq₀_nonneg k)
    exact Real.sq_sqrt hnn
  refine ⟨q₀, noise, ?_, ?_, ?_⟩
  · refine ⟨c / 2, C, by positivity, fun k => ?_⟩
    rw [hq₀_sq k]
    refine ⟨hq₀_nonneg k, ?_⟩
    have hsn : 0 ≤ ∑ i : Fin (n + 1), (noise i k) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith [(hcomp k).2]
  · intro i
    refine ⟨ε, ε, hε_pos, fun k => ?_⟩
    rw [hnoise_sq i k]
    exact ⟨le_rfl, le_rfl⟩
  · intro k
    rw [hq₀_sq k]
    ring
