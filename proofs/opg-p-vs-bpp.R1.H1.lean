import OMAReductions.R_opg_p_vs_bpp_R1
import Mathlib

/-! Proof of opg-p-vs-bpp.R1.H1.
Any two-thirds BPP verifier satisfies the 1/3–2/3 acceptance-gap promise, and its strict
majority vote agrees pointwise with `L`. -/

open Computability

theorem OMA.solution : OMA.R_opg_p_vs_bpp_R1.H1 := by
  intro hderand L ⟨p, V, hV, hacc⟩
  have hgap : ∀ x : ℕ,
      let m := p.eval (encodeNat x).length
      let c := ((Finset.range (2 ^ m)).filter fun r => V (Nat.pair x r) = true).card
      3 * c ≤ 2 ^ m ∨ 2 * 2 ^ m ≤ 3 * c := by
    intro x
    dsimp only
    have hx := hacc x
    cases hLx : L x
    · left
      rw [hLx] at hx
      have htot := Finset.card_filter_add_card_filter_not
        (s := Finset.range (2 ^ p.eval (encodeNat x).length))
        (p := fun r => V (Nat.pair x r) = true)
      rw [Finset.card_range] at htot
      have hfalse_eq :
          ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter fun r => V (Nat.pair x r) = false) =
          ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter fun r => ¬ (V (Nat.pair x r) = true)) := by
        ext r; simp
      rw [hfalse_eq] at hx
      omega
    · right
      rw [hLx] at hx
      exact hx
  have hmaj : (fun x : ℕ =>
      decide (2 ^ p.eval (encodeNat x).length <
        2 * ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
          fun r => V (Nat.pair x r) = true).card)) = L := by
    funext x
    have hpow : 0 < 2 ^ p.eval (encodeNat x).length := Nat.pos_of_ne_zero (by positivity)
    have hx := hacc x
    cases hLx : L x
    · rw [hLx] at hx
      have htot := Finset.card_filter_add_card_filter_not
        (s := Finset.range (2 ^ p.eval (encodeNat x).length))
        (p := fun r => V (Nat.pair x r) = true)
      rw [Finset.card_range] at htot
      have hfalse_eq :
          ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter fun r => V (Nat.pair x r) = false) =
          ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter fun r => ¬ (V (Nat.pair x r) = true)) := by
        ext r; simp
      rw [hfalse_eq] at hx
      exact decide_eq_false (by omega)
    · rw [hLx] at hx
      exact decide_eq_true (by omega)
  rw [← hmaj]
  exact hderand p V hV hgap
