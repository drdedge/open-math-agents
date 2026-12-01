import OMAReductions.R_oeis_a082449_R1

open OMA.S_oeis_a082449

private lemma gpf_mem_primeFactors {m : ℕ} (hm : 2 ≤ m) :
    gpf m ∈ m.primeFactors := by
  have hne : m.primeFactors.Nonempty := by
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact ⟨q, Nat.mem_primeFactors.mpr ⟨hqp, hqd, by omega⟩⟩
  obtain ⟨q, hq, hsup⟩ := Finset.exists_mem_eq_sup m.primeFactors hne id
  simpa [gpf, hsup] using hq

private lemma iterStepsAux_le_treeDepthAux :
    ∀ fuel p : ℕ, iterStepsAux fuel p ≤ treeDepthAux fuel p
  | 0, _ => le_rfl
  | fuel + 1, p => by
    unfold iterStepsAux treeDepthAux
    split_ifs with h
    · exact le_rfl
    · have hm : 2 ≤ p - 1 := by omega
      have hmem : gpf (p - 1) ∈ (p - 1).primeFactors := gpf_mem_primeFactors hm
      have h1 := iterStepsAux_le_treeDepthAux fuel (gpf (p - 1))
      have h2 : treeDepthAux fuel (gpf (p - 1)) ≤
          (p - 1).primeFactors.sup (fun q => treeDepthAux fuel q) :=
        Finset.le_sup (f := fun q => treeDepthAux fuel q) hmem
      omega

private lemma treeDepthAux_of_le_two :
    ∀ fuel p : ℕ, p ≤ 2 → treeDepthAux fuel p = 0
  | 0, _, _ => rfl
  | _ + 1, p, hp => by simp [treeDepthAux, hp]

private lemma treeDepthAux_eq_of_le :
    ∀ p fuel₁ fuel₂ : ℕ, p ≤ fuel₁ → p ≤ fuel₂ →
      treeDepthAux fuel₁ p = treeDepthAux fuel₂ p := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro fuel₁ fuel₂ h₁ h₂
    by_cases hp : p ≤ 2
    · rw [treeDepthAux_of_le_two _ _ hp, treeDepthAux_of_le_two _ _ hp]
    · obtain ⟨f₁, rfl⟩ : ∃ f₁, fuel₁ = f₁ + 1 := ⟨fuel₁ - 1, by omega⟩
      obtain ⟨f₂, rfl⟩ : ∃ f₂, fuel₂ = f₂ + 1 := ⟨fuel₂ - 1, by omega⟩
      simp only [treeDepthAux, hp, ↓reduceIte]
      congr 1
      apply Finset.sup_congr rfl
      intro q hq
      have hqp : q ≤ p - 1 := Nat.le_of_mem_primeFactors hq
      exact ih q (by omega) f₁ f₂ (by omega) (by omega)

private lemma exists_prime_treeDepth_eq :
    ∀ p : ℕ, p.Prime → ∀ n ≤ treeDepth p,
      ∃ q : ℕ, q.Prime ∧ treeDepth q = n ∧ q ≤ p := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro hp n hn
    by_cases heq : n = treeDepth p
    · exact ⟨p, hp, heq.symm, le_rfl⟩
    · have hgt : 0 < treeDepth p := by omega
      have hp2 : ¬ p ≤ 2 := by
        intro hle
        have := treeDepthAux_of_le_two p p hle
        change treeDepth p = 0 at this
        omega
      have hne : (p - 1).primeFactors.Nonempty := by
        obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : p - 1 ≠ 1)
        exact ⟨q, Nat.mem_primeFactors.mpr ⟨hqp, hqd, by omega⟩⟩
      obtain ⟨r, hr, hsup⟩ :=
        Finset.exists_mem_eq_sup (p - 1).primeFactors hne (fun q => treeDepthAux (p - 1) q)
      have htd : treeDepth p = 1 + treeDepthAux (p - 1) r := by
        have hstep : treeDepth p = treeDepthAux ((p - 1) + 1) p := by
          unfold treeDepth
          congr 1
          omega
        rw [hstep, treeDepthAux]
        simp [hp2, hsup]
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hrle : r ≤ p - 1 := Nat.le_of_mem_primeFactors hr
      have hrtd : treeDepthAux (p - 1) r = treeDepth r :=
        treeDepthAux_eq_of_le r (p - 1) r hrle le_rfl
      rw [hrtd] at htd
      obtain ⟨q, hqp, hqd, hqr⟩ := ih r (by omega) hrp n (by omega)
      exact ⟨q, hqp, hqd, hqr.trans (by omega)⟩

theorem OMA.solution : OMA.R_oeis_a082449_R1.H1 := by
  intro n p hp hn
  exact exists_prime_treeDepth_eq p hp n (hn.trans (iterStepsAux_le_treeDepthAux p p))
