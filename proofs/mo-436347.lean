import OMAStatements.S_mo_436347

open OMA.S_mo_436347

theorem OMA.solution : type_of% @OMA.S_mo_436347.main := by
  intro k a
  let b : ℕ := a % 2 ^ k
  let x : ℕ → Bool := fun i => b.testBit i
  refine ⟨x, ?_, ?_⟩
  · intro i hi
    simp only [x, b, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and]
  · intro hml
    let T : ℕ → ℕ × ℕ → Prop := fun n w => w.1 = k + n ∧ w.2 = b
    have hT : IsTest T := by
      refine ⟨?_, ?_⟩
      · have hp1 : PrimrecPred (fun p : ℕ × (ℕ × ℕ) => p.2.1 = k + p.1) :=
          Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.nat_add.comp (Primrec.const k) Primrec.fst)
        have hp2 : PrimrecPred (fun p : ℕ × (ℕ × ℕ) => p.2.2 = b) :=
          Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const b)
        exact (hp1.and hp2).computablePred.to_re
      · intro n s hs
        have hsub : s ⊆ {(k + n, b)} := by
          intro w hw
          have hTw := hs w hw
          simp only [Finset.mem_singleton]
          exact Prod.ext hTw.1 hTw.2
        calc
          ∑ w ∈ s, (1 / 2 : ℝ) ^ w.1
              ≤ ∑ w ∈ ({(k + n, b)} : Finset (ℕ × ℕ)), (1 / 2 : ℝ) ^ w.1 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ = (1 / 2 : ℝ) ^ (k + n) := by simp
          _ ≤ (1 / 2 : ℝ) ^ n := by
                rw [pow_add]
                have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
                have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
                nlinarith
    obtain ⟨n, hn⟩ := hml T hT
    apply hn (k + n, b) ⟨rfl, rfl⟩
    intro i _hi
    rfl
