import OMAStatements.S_mo_156128

open OMA.S_mo_156128

private lemma cnt_succ (n x : ℕ) :
    cnt n (x + 1) = cnt n x + if Nat.Coprime (x + 1) n then 1 else 0 := by
  unfold cnt
  have hIcc : Finset.Icc 1 (x + 1) = insert (x + 1) (Finset.Icc 1 x) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : x + 1 ∉ Finset.Icc 1 x := by simp
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun hm => hnot (Finset.mem_filter.mp hm).1)]
  · rfl

private lemma cnt_zero (n : ℕ) : cnt n 0 = 0 := by
  unfold cnt; simp

private def checkBlock (n phi bound : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, lo, c =>
    let c' := c + if Nat.ble 1 lo && Nat.beq (Nat.gcd lo n) 1 then 1 else 0
    if Nat.blt lo n && Nat.blt (lo * phi + bound) (n * c') then none else some c'
  | d + 1, lo, c =>
    match checkBlock n phi bound d lo c with
    | none => none
    | some c1 => checkBlock n phi bound d (lo + (1 <<< d)) c1

private lemma checkBlock_spec (n phi bound d lo c c' : ℕ)
    (hc : c = if lo = 0 then 0 else cnt n (lo - 1))
    (h : checkBlock n phi bound d lo c = some c') :
    c' = cnt n (lo + 2 ^ d - 1) ∧
    ∀ x, lo ≤ x → x < lo + 2 ^ d → x < n →
      (n : ℤ) * (cnt n x : ℤ) - (x : ℤ) * (phi : ℤ) ≤ (bound : ℤ) := by
  induction d generalizing lo c c' with
  | zero =>
    simp only [checkBlock] at h
    have hc'_eq : c + (if (Nat.ble 1 lo && Nat.beq (Nat.gcd lo n) 1) = true then 1 else 0) =
        cnt n lo := by
      cases lo with
      | zero => simp [hc, cnt_zero]
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hc
        rw [hc, cnt_succ]
        congr 1
        have h1 : Nat.ble 1 (m + 1) = true := Nat.ble_eq.mpr (by omega)
        simp only [h1, Bool.true_and, Nat.beq_eq, Nat.Coprime]
    rw [hc'_eq] at h
    by_cases hbad : (Nat.blt lo n && Nat.blt (lo * phi + bound) (n * cnt n lo)) = true
    · rw [if_pos hbad] at h; cases h
    · rw [if_neg hbad] at h
      injection h with hval
      rw [← hval]
      refine ⟨by simp, fun x hx1 hx2 hxn => ?_⟩
      have hx : x = lo := by omega
      rw [hx] at hxn ⊢
      simp only [Bool.and_eq_true, Nat.blt_eq, not_and, not_lt] at hbad
      have hle : n * cnt n lo ≤ lo * phi + bound := hbad hxn
      omega
  | succ d ih =>
    simp only [checkBlock, Nat.shiftLeft_eq, one_mul] at h
    cases h1 : checkBlock n phi bound d lo c with
    | none => rw [h1] at h; simp at h
    | some c1 =>
      rw [h1] at h
      obtain ⟨hc1, hle1⟩ := ih lo c c1 hc h1
      have hpos : lo + 2 ^ d ≠ 0 := by
        have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        omega
      have hc1' : c1 = if lo + 2 ^ d = 0 then 0 else cnt n (lo + 2 ^ d - 1) := by
        rw [if_neg hpos]; exact hc1
      obtain ⟨hc2, hle2⟩ := ih (lo + 2 ^ d) c1 c' hc1' h
      refine ⟨?_, fun x hx1 hx2 hxn => ?_⟩
      · rw [hc2]; congr 1; rw [Nat.pow_succ]; omega
      · by_cases hmid : x < lo + 2 ^ d
        · exact hle1 x hx1 hmid hxn
        · exact hle2 x (by omega) (by rw [Nat.pow_succ] at hx2; omega) hxn

private lemma primorial_2 : primorial 2 = 2 := by decide +kernel
private lemma primorial_3 : primorial 3 = 6 := by decide +kernel
private lemma primorial_5 : primorial 5 = 30 := by decide +kernel
private lemma primorial_7 : primorial 7 = 210 := by decide +kernel
private lemma primorial_11 : primorial 11 = 2310 := by decide +kernel

private lemma totient_2 : Nat.totient 2 = 1 := by decide +kernel
private lemma totient_6 : Nat.totient 6 = 2 := by decide +kernel
private lemma totient_30 : Nat.totient 30 = 8 := by decide +kernel
private lemma totient_210 : Nat.totient 210 = 48 := by decide +kernel
private lemma totient_2310 : Nat.totient 2310 = 480 := by
  have h1 : Nat.totient (210 * 11) = Nat.totient 210 * Nat.totient 11 :=
    Nat.totient_mul (by decide)
  have h2 : Nat.totient 11 = 10 := by decide +kernel
  rw [show (2310 : ℕ) = 210 * 11 by norm_num, h1, totient_210, h2]

private lemma solve_case (n phi bound x0 c0 d : ℕ) (hn : n ≤ 2 ^ d)
    (hphi : Nat.totient n = phi)
    (hx0_1 : 1 ≤ x0) (hx0_n : x0 ≤ n - 1)
    (hcnt_x0 : cnt n x0 = c0)
    (hdev_x0 : (n : ℤ) * (c0 : ℤ) - (x0 : ℤ) * (phi : ℤ) = (bound : ℤ))
    (hblk : (checkBlock n phi bound d 0 0).isSome = true) :
    (∃ x ∈ Finset.Icc 1 (n - 1), dev n x = (bound : ℤ)) ∧
    (∀ x ∈ Finset.Icc 1 (n - 1), dev n x ≤ (bound : ℤ)) := by
  refine ⟨⟨x0, Finset.mem_Icc.mpr ⟨hx0_1, hx0_n⟩, ?_⟩, fun x hx => ?_⟩
  · unfold dev; rw [hcnt_x0, hphi]; exact hdev_x0
  · obtain ⟨cEnd, hcEnd⟩ := Option.isSome_iff_exists.mp hblk
    obtain ⟨_, hle⟩ := checkBlock_spec n phi bound d 0 0 cEnd (by simp) hcEnd
    have hx1 := (Finset.mem_Icc.mp hx).1
    have hxn := (Finset.mem_Icc.mp hx).2
    unfold dev
    rw [hphi]
    exact hle x (Nat.zero_le x) (by omega) (by omega)

private lemma chk2 : (checkBlock 2 1 1 2 0 0).isSome = true := by decide +kernel
private lemma chk6 : (checkBlock 6 2 4 3 0 0).isSome = true := by decide +kernel
private lemma chk30 : (checkBlock 30 8 28 5 0 0).isSome = true := by decide +kernel
private lemma chk210 : (checkBlock 210 48 318 8 0 0).isSome = true := by decide +kernel
private lemma chk2310 : (checkBlock 2310 480 5820 12 0 0).isSome = true := by decide +kernel

private lemma cnt_2_1 : cnt 2 1 = 1 := by decide +kernel
private lemma cnt_6_1 : cnt 6 1 = 1 := by decide +kernel
private lemma cnt_30_19 : cnt 30 19 = 6 := by decide +kernel
private lemma cnt_210_199 : cnt 210 199 = 47 := by decide +kernel
private lemma cnt_2310_113 : cnt 2310 113 = 26 := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_156128.main := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · rw [primorial_2]
    exact solve_case 2 1 1 1 1 2 (by omega) totient_2 (by omega) (by omega) cnt_2_1 (by norm_num) chk2
  · rw [primorial_3]
    exact solve_case 6 2 4 1 1 3 (by omega) totient_6 (by omega) (by omega) cnt_6_1 (by norm_num) chk6
  · rw [primorial_5]
    exact solve_case 30 8 28 19 6 5 (by omega) totient_30 (by omega) (by omega) cnt_30_19 (by norm_num) chk30
  · rw [primorial_7]
    exact solve_case 210 48 318 199 47 8 (by omega) totient_210 (by omega) (by omega) cnt_210_199 (by norm_num) chk210
  · rw [primorial_11]
    exact solve_case 2310 480 5820 113 26 12 (by omega) totient_2310 (by omega) (by omega) cnt_2310_113 (by norm_num) chk2310
