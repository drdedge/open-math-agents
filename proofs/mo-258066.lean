import OMAStatements.S_mo_258066
import Mathlib

namespace MO258066Aux

open OMA.S_mo_258066

def F (a : ℕ) : ℕ := 2 + 3 * ((a + 2) / 3)
def G (a : ℕ) : ℕ := 5 + 3 * ((a + 1) / 3)

theorem pd_inv {H : ℕ → ℕ} {a b k : ℕ} (h : PD H a b k) :
    (b = H a ∧ k = 0) ∨ (∃ k', k = k' + 1 ∧ a < b ∧ b < H a ∧ PD H b (H a) k') := by
  cases h with
  | proj => exact Or.inl ⟨rfl, rfl⟩
  | step h1 h2 h3 => exact Or.inr ⟨_, rfl, h1, h2, h3⟩

theorem kupF : Kup 3 F := by
  refine ⟨fun a => ?_, fun a b h => ?_, fun a => ?_, ?_⟩
  · simp only [F]; omega
  · simp only [F]; omega
  · simp only [F]; omega
  · simp only [F]

theorem kupG : Kup 3 G := by
  refine ⟨fun a => ?_, fun a b h => ?_, fun a => ?_, ?_⟩
  · simp only [G]; omega
  · simp only [G]; omega
  · simp only [G]; omega
  · simp only [G]

theorem noChain : ∀ k x : ℕ, x % 3 = 2 → ¬ PD G x (x + 3) k := by
  intro k
  induction k with
  | zero =>
    intro x hx h
    rcases pd_inv h with ⟨h1, _⟩ | ⟨k', hk, _⟩
    · simp only [G] at h1; omega
    · omega
  | succ k ih =>
    intro x hx h
    rcases pd_inv h with ⟨_, h2⟩ | ⟨k', hk, _, _, h3⟩
    · omega
    · have e : G x = (x + 3) + 3 := by simp only [G]; omega
      rw [e] at h3
      have hk' : k' = k := by omega
      subst hk'
      exact ih (x + 3) (by omega) h3

theorem boundG : Bound G 1 := by
  intro a b k h
  by_contra hk
  rcases pd_inv h with ⟨_, h2⟩ | ⟨k1, hk1, hab, hb, h3⟩
  · omega
  · rcases pd_inv h3 with ⟨_, h2⟩ | ⟨k2, hk2, hb2, hb3, h4⟩
    · omega
    · have e : G b = G a + 3 := by simp only [G] at hb hb3 ⊢; omega
      rw [e] at h4
      exact noChain k2 (G a) (by simp only [G]; omega) h4

theorem pdF : PD F 0 1 2 := by
  have e0 : F 0 = 2 := by simp [F]
  have e1 : F 1 = 5 := by simp [F]
  have e2 : F 2 = 5 := by simp [F]
  have h0 : PD F 2 (F 2) 0 := PD.proj 2
  rw [e2] at h0
  have h1' : PD F 1 2 1 := PD.step (by norm_num) (by rw [e1]; norm_num) (by rw [e1]; exact h0)
  exact PD.step (by norm_num) (by rw [e0]; norm_num) (by rw [e0]; exact h1')

end MO258066Aux

open OMA.S_mo_258066 MO258066Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258066.main) := by
  intro h
  have key := h 3 (by norm_num) F G kupF kupG (fun a => by simp only [F, G]; omega) 1
  have := key.mpr boundG 0 1 2 pdF
  omega
