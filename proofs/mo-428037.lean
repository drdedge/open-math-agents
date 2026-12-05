import OMAStatements.S_mo_428037
import Mathlib

open OMA.S_mo_428037 in
theorem aux_pos_mo_428037 (σ : ℕ → Bool) (k : ℕ) : 0 < f σ k := by
  unfold f
  rw [Set.ncard_pos]
  exact ⟨fun i => σ (0 + i), 0, fun i => rfl⟩

open OMA.S_mo_428037 in
theorem aux_mul_mo_428037 (σ : ℕ → Bool) (k l : ℕ) : f σ (k + l) ≤ f σ k * f σ l := by
  unfold f
  rw [← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn
    (fun w : Fin (k + l) → Bool =>
      ((fun i : Fin k => w (Fin.castAdd l i)), (fun j : Fin l => w (Fin.natAdd k j)))) ?_ ?_
  · rintro w ⟨n, hn⟩
    refine Set.mem_prod.mpr ⟨⟨n, fun i => ?_⟩, ⟨n + k, fun j => ?_⟩⟩
    · simpa using hn (Fin.castAdd l i)
    · have := hn (Fin.natAdd k j)
      simpa [add_assoc] using this
  · intro w _ w' _ h
    simp only [Prod.mk.injEq] at h
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · exact congrFun h.1 a
    · exact congrFun h.2 b

open Filter Topology OMA.S_mo_428037 in
theorem OMA.solution : type_of% @OMA.S_mo_428037.main := by
  intro σ
  have hsub : Subadditive (fun k => Real.logb 2 (f σ k)) := by
    intro m n
    show Real.logb 2 (f σ (m + n)) ≤ Real.logb 2 (f σ m) + Real.logb 2 (f σ n)
    have hm : (0 : ℝ) < f σ m := by exact_mod_cast aux_pos_mo_428037 σ m
    have hn : (0 : ℝ) < f σ n := by exact_mod_cast aux_pos_mo_428037 σ n
    have hmn : (0 : ℝ) < f σ (m + n) := by exact_mod_cast aux_pos_mo_428037 σ (m + n)
    rw [← Real.logb_mul hm.ne' hn.ne']
    apply Real.logb_le_logb_of_le (by norm_num) hmn
    exact_mod_cast aux_mul_mo_428037 σ m n
  refine ⟨hsub.lim, hsub.tendsto_lim ⟨0, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  show 0 ≤ Real.logb 2 (f σ n) / n
  apply div_nonneg _ (Nat.cast_nonneg n)
  apply Real.logb_nonneg (by norm_num)
  have h1 : 1 ≤ f σ n := aux_pos_mo_428037 σ n
  exact_mod_cast h1
