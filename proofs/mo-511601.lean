import OMAStatements.S_mo_511601
import Mathlib

open OMA.S_mo_511601

namespace S511601

def E (a b : Option ℕ) : Prop :=
  (∃ n : ℕ, a = some n ∧ b = some (n + 1)) ∨ (a = none ∧ b = some 2)

def rk : Option ℕ → ℕ
  | none => 0
  | some n => n

theorem E_lt {a b : Option ℕ} (h : E a b) : rk a < rk b := by
  rcases h with ⟨n, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [rk]
  · simp [rk]

theorem wf : WellFounded E :=
  Subrelation.wf (r := InvImage (· < ·) rk) (fun {a b} h => E_lt h)
    (InvImage.wf rk Nat.lt_wfRel.wf)

theorem lub (v : Option ℕ) : IsLUB {n | ∃ u, E u v ∧ n = rk u + 1} (rk v) := by
  constructor
  · rintro n ⟨u, hu, rfl⟩
    exact E_lt hu
  · intro b hb
    rcases v with _ | m
    · exact Nat.zero_le b
    · rcases m with _ | m
      · exact Nat.zero_le b
      · apply hb
        exact ⟨some m, Or.inl ⟨m, rfl, rfl⟩, rfl⟩

end S511601

open S511601 in
theorem OMA.solution : type_of% @OMA.S_mo_511601.main := by
  refine ⟨Option ℕ, E, rk, ⟨none⟩, ?_, wf, lub, ?_⟩
  · intro v
    rcases v with _ | n
    · exact ⟨some 2, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨some (n + 1), Or.inl ⟨n, rfl, rfl⟩⟩
  · rintro ⟨_, h⟩
    obtain ⟨w, hw, hodd, _⟩ := h none (by simp [rk])
    rcases hw with ⟨n, hn, _⟩ | ⟨_, rfl⟩
    · exact absurd hn (by simp)
    · exact hodd (by simp [rk])
