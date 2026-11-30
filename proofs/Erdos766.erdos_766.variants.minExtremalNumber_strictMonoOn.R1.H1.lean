import OMAReductions.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R1
import Mathlib

/-! Proof of Erdos766.erdos_766.variants.minExtremalNumber_strictMonoOn.R1.H1.
For `k < 5`, `Set.Ioc k (k ^ 2 / 4)` is empty; for `k ≥ 5`, the adjacent-step extremal separation
lifts to `minExtremalNumber n k l < minExtremalNumber n k (l + 1)` in `ℕ∞` and hence to
`StrictMonoOn` on `Set.Ioc k (k ^ 2 / 4)`. -/

open Filter

theorem OMA.solution :
    OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R1.H1 := by
  intro h k
  by_cases hk : 5 ≤ k
  · obtain ⟨N₀, hN₀⟩ := h k hk
    refine eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩
    have hstep : ∀ l : ℕ, k < l → l + 1 ≤ k ^ 2 / 4 →
        Erdos766.minExtremalNumber n k l < Erdos766.minExtremalNumber n k (l + 1) := by
      intro l hkl hl1
      obtain ⟨G₁, hG₁, hlt⟩ := hN₀ n hn l hkl hl1
      have hle1 : Erdos766.minExtremalNumber n k l ≤ (SimpleGraph.extremalNumber n G₁ : ℕ∞) :=
        Erdos766.minExtremalNumber_le n G₁ hG₁
      have hlt_coe : (SimpleGraph.extremalNumber n G₁ : ℕ∞) <
          ((SimpleGraph.extremalNumber n G₁ + 1 : ℕ) : ℕ∞) := by
        exact_mod_cast Nat.lt_succ_self (SimpleGraph.extremalNumber n G₁)
      have hle2 : ((SimpleGraph.extremalNumber n G₁ + 1 : ℕ) : ℕ∞) ≤
          Erdos766.minExtremalNumber n k (l + 1) := by
        unfold Erdos766.minExtremalNumber
        refine le_iInf₂ fun G₂ hG₂ => ?_
        exact_mod_cast Nat.succ_le_of_lt (hlt G₂ hG₂)
      exact lt_of_le_of_lt hle1 (lt_of_lt_of_le hlt_coe hle2)
    intro a ha b hb hab
    have hmain : ∀ d : ℕ, a + d + 1 ≤ k ^ 2 / 4 →
        Erdos766.minExtremalNumber n k a < Erdos766.minExtremalNumber n k (a + d + 1) := by
      intro d
      induction d with
      | zero =>
        intro hd
        exact hstep a ha.1 hd
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hnext := hstep (a + d + 1) (by have := ha.1; omega) (by omega)
        exact lt_trans hprev hnext
    have hbd : b = a + (b - a - 1) + 1 := by omega
    rw [hbd]
    exact hmain (b - a - 1) (by have := hb.2; omega)
  · refine Eventually.of_forall fun n a ha _ _ => ?_
    have hk_le : k ^ 2 / 4 ≤ k := by
      have : k ≤ 4 := by omega
      interval_cases k <;> norm_num
    have := ha.1
    have := ha.2
    omega
