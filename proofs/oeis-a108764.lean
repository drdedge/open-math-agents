import OMAStatements.S_oeis_a108764

open OMA.S_oeis_a108764

private def checkValid (r : ℕ × ℕ) (p : ℕ) : Bool :=
  decide (Nat.Prime p) && decide (Nat.Prime (partner r p)) &&
    decide ((p + 1) * r.2 = (partner r p + 1) * r.1)

private def witnessP (r : ℕ × ℕ) : ℕ :=
  match r with
  | (1, 1) => 2
  | (2, 1) => 5
  | (3, 2) => 5
  | (3, 1) => 11
  | (4, 3) => 3
  | (5, 2) => 19
  | (5, 3) => 19
  | (4, 1) => 11
  | (5, 4) => 29
  | (7, 3) => 13
  | (8, 5) => 31
  | (7, 2) => 13
  | (7, 5) => 41
  | (8, 3) => 7
  | (7, 4) => 13
  | (5, 1) => 19
  | _ => 0

private lemma witness_all_ok :
    positivePairs.all (fun r =>
      let p := witnessP r
      (0 < p) && checkValid r p &&
      ((List.range p).all (fun k => !checkValid r k)) &&
      decide (p * partner r p ∈ semiprimes)) = true := by
  decide +kernel

private lemma positivePairs_len : positivePairs.length = 16 := by decide +kernel

private lemma checkValid_iff (r : ℕ × ℕ) (p : ℕ) :
    checkValid r p = true ↔ validNumerator r p := by
  simp [checkValid, validNumerator, and_assoc]

private lemma encode_mem_of_all (r : ℕ × ℕ) (hr : r ∈ positivePairs) :
    encode r ∈ semiprimes := by
  have hall := List.all_eq_true.mp witness_all_ok r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hall
  rcases hall with ⟨⟨⟨hpos, hval⟩, hmin⟩, hmem⟩
  have hv : validNumerator r (witnessP r) := (checkValid_iff r (witnessP r)).mp hval
  have hsInf : sInf {p : ℕ | validNumerator r p} = witnessP r := by
    apply le_antisymm
    · exact Nat.sInf_le hv
    · apply le_csInf ⟨witnessP r, hv⟩
      intro k hk
      by_contra hlt
      have hlt' : k < witnessP r := Nat.lt_of_not_ge hlt
      have hk_false : checkValid r k = false := hmin k (List.mem_range.mpr hlt')
      have hk_true : checkValid r k = true := (checkValid_iff r k).mpr hk
      rw [hk_false] at hk_true
      exact Bool.false_ne_true hk_true
  have hne0 : witnessP r ≠ 0 := Nat.ne_of_gt hpos
  unfold encode
  simp only [hsInf, hne0, ↓reduceIte]
  exact hmem

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a108764.main) := by
  intro h
  have hfilt : positivePairs.filter (fun r => decide (encode r ∈ semiprimes)) = positivePairs := by
    rw [List.filter_eq_self]
    intro r hr
    exact decide_eq_true (encode_mem_of_all r hr)
  rw [hfilt, positivePairs_len] at h
  omega
