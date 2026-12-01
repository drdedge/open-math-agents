import OMAStatements.S_mo_338246

open OMA.S_mo_338246

private inductive ExprClass (f : ℕ → ℕ) : Prop
  | const (k : ℕ) (h : ∀ n, 2 ≤ n → f n = k)
  | poly (P : Polynomial ℕ) (heq : ∀ n, 2 ≤ n → f n = P.eval n)
      (hge : ∀ n, 2 ≤ n → n ≤ f n) (hmono : StrictMonoOn f {n | 2 ≤ n})
  | exp (hge : ∀ n, 2 ≤ n → 2 ^ n ≤ f n) (hmono : StrictMonoOn f {n | 2 ≤ n})

private lemma exprClass_monotone {f : ℕ → ℕ} (hc : ExprClass f) :
    MonotoneOn f {n | 2 ≤ n} := by
  rcases hc with ⟨k, h⟩ | ⟨_, _, _, hmono⟩ | ⟨_, hmono⟩
  · intro a ha b hb _
    rw [h a ha, h b hb]
  · exact hmono.monotoneOn
  · exact hmono.monotoneOn

private lemma exprClass_ge_one {f : ℕ → ℕ} (hc : ExprClass f) (hne0 : ¬ ∀ n, 2 ≤ n → f n = 0) :
    ∀ n, 2 ≤ n → 1 ≤ f n := by
  rcases hc with ⟨k, h⟩ | ⟨_, _, hge, _⟩ | ⟨hge, _⟩
  · have hk : k ≠ 0 := fun hk0 => hne0 (fun n hn => by rw [h n hn, hk0])
    intro n hn
    rw [h n hn]
    omega
  · intro n hn
    have := hge n hn
    omega
  · intro n hn
    have := hge n hn
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    omega

private lemma expr_classify (e : Expr) : ExprClass e.eval := by
  induction e with
  | zero => exact .const 0 (fun _ _ => rfl)
  | one => exact .const 1 (fun _ _ => rfl)
  | input =>
      exact .poly Polynomial.X (fun n _ => by simp [Expr.eval])
        (fun n _ => le_rfl) (fun _ _ _ _ h => h)
  | add a b iha ihb =>
      have hmb := exprClass_monotone ihb
      have hma := exprClass_monotone iha
      rcases iha with ⟨ka, ha⟩ | ⟨Pa, haeq, hage, hamono⟩ | ⟨hage, hamono⟩
      · rcases ihb with ⟨kb, hb⟩ | ⟨Pb, hbeq, hbge, hbmono⟩ | ⟨hbge, hbmono⟩
        · exact .const (ka + kb) (fun n hn => by simp [Expr.eval, ha n hn, hb n hn])
        · refine .poly (Polynomial.C ka + Pb) ?_ ?_ ?_
          · intro n hn; simp [Expr.eval, ha n hn, hbeq n hn]
          · intro n hn; simp only [Expr.eval]; have := hbge n hn; omega
          · intro x hx y hy hxy
            simp only [Expr.eval, ha x hx, ha y hy]
            exact Nat.add_lt_add_left (hbmono hx hy hxy) ka
        · refine .exp ?_ ?_
          · intro n hn; simp only [Expr.eval]; have := hbge n hn; omega
          · intro x hx y hy hxy
            simp only [Expr.eval, ha x hx, ha y hy]
            exact Nat.add_lt_add_left (hbmono hx hy hxy) ka
      · rcases ihb with ⟨kb, hb⟩ | ⟨Pb, hbeq, hbge, hbmono⟩ | ⟨hbge, hbmono⟩
        · refine .poly (Pa + Polynomial.C kb) ?_ ?_ ?_
          · intro n hn; simp [Expr.eval, haeq n hn, hb n hn]
          · intro n hn; simp only [Expr.eval]; have := hage n hn; omega
          · intro x hx y hy hxy
            simp only [Expr.eval, hb x hx, hb y hy]
            exact Nat.add_lt_add_right (hamono hx hy hxy) kb
        · refine .poly (Pa + Pb) ?_ ?_ ?_
          · intro n hn; simp [Expr.eval, haeq n hn, hbeq n hn]
          · intro n hn; simp only [Expr.eval]; have := hage n hn; omega
          · intro x hx y hy hxy
            simp only [Expr.eval]
            exact Nat.add_lt_add (hamono hx hy hxy) (hbmono hx hy hxy)
        · refine .exp ?_ ?_
          · intro n hn; simp only [Expr.eval]; have := hbge n hn; omega
          · intro x hx y hy hxy
            simp only [Expr.eval]
            exact Nat.add_lt_add (hamono hx hy hxy) (hbmono hx hy hxy)
      · refine .exp ?_ ?_
        · intro n hn; simp only [Expr.eval]; have := hage n hn; omega
        · intro x hx y hy hxy
          simp only [Expr.eval]
          exact Nat.add_lt_add_of_lt_of_le (hamono hx hy hxy) (hmb hx hy hxy.le)
  | mul a b iha ihb =>
      have hmb := exprClass_monotone ihb
      have hma := exprClass_monotone iha
      rcases iha with ⟨ka, ha⟩ | ⟨Pa, haeq, hage, hamono⟩ | ⟨hage, hamono⟩
      · by_cases hka0 : ka = 0
        · exact .const 0 (fun n hn => by simp [Expr.eval, ha n hn, hka0])
        · have hka1 : 1 ≤ ka := by omega
          rcases ihb with ⟨kb, hb⟩ | ⟨Pb, hbeq, hbge, hbmono⟩ | ⟨hbge, hbmono⟩
          · exact .const (ka * kb) (fun n hn => by simp [Expr.eval, ha n hn, hb n hn])
          · refine .poly (Polynomial.C ka * Pb) ?_ ?_ ?_
            · intro n hn; simp [Expr.eval, ha n hn, hbeq n hn]
            · intro n hn
              simp only [Expr.eval, ha n hn]
              calc n ≤ b.eval n := hbge n hn
                _ = 1 * b.eval n := (one_mul _).symm
                _ ≤ ka * b.eval n := Nat.mul_le_mul_right _ hka1
            · intro x hx y hy hxy
              simp only [Expr.eval, ha x hx, ha y hy]
              exact Nat.mul_lt_mul_of_pos_left (hbmono hx hy hxy) (by omega)
          · refine .exp ?_ ?_
            · intro n hn
              simp only [Expr.eval, ha n hn]
              calc 2 ^ n ≤ b.eval n := hbge n hn
                _ = 1 * b.eval n := (one_mul _).symm
                _ ≤ ka * b.eval n := Nat.mul_le_mul_right _ hka1
            · intro x hx y hy hxy
              simp only [Expr.eval, ha x hx, ha y hy]
              exact Nat.mul_lt_mul_of_pos_left (hbmono hx hy hxy) (by omega)
      · rcases ihb with ⟨kb, hb⟩ | ⟨Pb, hbeq, hbge, hbmono⟩ | ⟨hbge, hbmono⟩
        · by_cases hkb0 : kb = 0
          · exact .const 0 (fun n hn => by simp [Expr.eval, hb n hn, hkb0])
          · have hkb1 : 1 ≤ kb := by omega
            refine .poly (Pa * Polynomial.C kb) ?_ ?_ ?_
            · intro n hn; simp [Expr.eval, haeq n hn, hb n hn]
            · intro n hn
              simp only [Expr.eval, hb n hn]
              calc n ≤ a.eval n := hage n hn
                _ = a.eval n * 1 := (mul_one _).symm
                _ ≤ a.eval n * kb := Nat.mul_le_mul_left _ hkb1
            · intro x hx y hy hxy
              simp only [Expr.eval, hb x hx, hb y hy]
              exact Nat.mul_lt_mul_of_pos_right (hamono hx hy hxy) (by omega)
        · refine .poly (Pa * Pb) ?_ ?_ ?_
          · intro n hn; simp [Expr.eval, haeq n hn, hbeq n hn]
          · intro n hn
            simp only [Expr.eval]
            have h1 : 1 ≤ b.eval n := by have := hbge n hn; omega
            calc n ≤ a.eval n := hage n hn
              _ = a.eval n * 1 := (mul_one _).symm
              _ ≤ a.eval n * b.eval n := Nat.mul_le_mul_left _ h1
          · intro x hx y hy hxy
            simp only [Expr.eval]
            have hx2 : 2 ≤ x := hx
            have hbx : 0 < b.eval x := by have := hbge x hx2; omega
            exact Nat.mul_lt_mul_of_lt_of_le' (hamono hx hy hxy) (hmb hx hy hxy.le) hbx
        · refine .exp ?_ ?_
          · intro n hn
            simp only [Expr.eval]
            have h1 : 1 ≤ a.eval n := by have := hage n hn; omega
            calc 2 ^ n ≤ b.eval n := hbge n hn
              _ = 1 * b.eval n := (one_mul _).symm
              _ ≤ a.eval n * b.eval n := Nat.mul_le_mul_right _ h1
          · intro x hx y hy hxy
            simp only [Expr.eval]
            have hx2 : 2 ≤ x := hx
            have hbx : 0 < b.eval x := by
              have := hbge x hx2
              have : 0 < 2 ^ x := by positivity
              omega
            exact Nat.mul_lt_mul_of_lt_of_le' (hamono hx hy hxy) (hmb hx hy hxy.le) hbx
      · by_cases hb0 : ∀ n, 2 ≤ n → b.eval n = 0
        · exact .const 0 (fun n hn => by simp [Expr.eval, hb0 n hn])
        · have hb1 := exprClass_ge_one ihb hb0
          refine .exp ?_ ?_
          · intro n hn
            simp only [Expr.eval]
            calc 2 ^ n ≤ a.eval n := hage n hn
              _ = a.eval n * 1 := (mul_one _).symm
              _ ≤ a.eval n * b.eval n := Nat.mul_le_mul_left _ (hb1 n hn)
          · intro x hx y hy hxy
            simp only [Expr.eval]
            exact Nat.mul_lt_mul_of_lt_of_le' (hamono hx hy hxy) (hmb hx hy hxy.le)
              (Nat.lt_of_lt_of_le Nat.zero_lt_one (hb1 x hx))
  | pow a b iha ihb =>
      rcases ihb with ⟨kb, hb⟩ | ⟨Pb, hbeq, hbge, hbmono⟩ | ⟨hbge, hbmono⟩
      · by_cases hkb0 : kb = 0
        · exact .const 1 (fun n hn => by simp [Expr.eval, hb n hn, hkb0])
        · have hkb1 : 1 ≤ kb := by omega
          rcases iha with ⟨ka, ha⟩ | ⟨Pa, haeq, hage, hamono⟩ | ⟨hage, hamono⟩
          · exact .const (ka ^ kb) (fun n hn => by simp [Expr.eval, ha n hn, hb n hn])
          · refine .poly (Pa ^ kb) ?_ ?_ ?_
            · intro n hn; simp [Expr.eval, haeq n hn, hb n hn]
            · intro n hn
              simp only [Expr.eval, hb n hn]
              have ha1 : 1 ≤ a.eval n := by have := hage n hn; omega
              calc n ≤ a.eval n := hage n hn
                _ = a.eval n ^ 1 := (pow_one _).symm
                _ ≤ a.eval n ^ kb := Nat.pow_le_pow_right ha1 hkb1
            · intro x hx y hy hxy
              simp only [Expr.eval, hb x hx, hb y hy]
              exact Nat.pow_lt_pow_left (hamono hx hy hxy) hkb0
          · refine .exp ?_ ?_
            · intro n hn
              simp only [Expr.eval, hb n hn]
              have ha1 : 1 ≤ a.eval n := by
                have := hage n hn; have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega); omega
              calc 2 ^ n ≤ a.eval n := hage n hn
                _ = a.eval n ^ 1 := (pow_one _).symm
                _ ≤ a.eval n ^ kb := Nat.pow_le_pow_right ha1 hkb1
            · intro x hx y hy hxy
              simp only [Expr.eval, hb x hx, hb y hy]
              exact Nat.pow_lt_pow_left (hamono hx hy hxy) hkb0
      · rcases iha with ⟨ka, ha⟩ | ⟨Pa, haeq, hage, hamono⟩ | ⟨hage, hamono⟩
        · by_cases hka0 : ka = 0
          · refine .const 0 (fun n hn => ?_)
            have hbn : 0 < b.eval n := by have := hbge n hn; omega
            simp [Expr.eval, ha n hn, hka0, Nat.zero_pow hbn]
          · by_cases hka1 : ka = 1
            · exact .const 1 (fun n hn => by simp [Expr.eval, ha n hn, hka1])
            · have hka2 : 2 ≤ ka := by omega
              refine .exp ?_ ?_
              · intro n hn
                simp only [Expr.eval, ha n hn]
                calc 2 ^ n ≤ 2 ^ b.eval n := Nat.pow_le_pow_right (by omega) (hbge n hn)
                  _ ≤ ka ^ b.eval n := Nat.pow_le_pow_left hka2 _
              · intro x hx y hy hxy
                simp only [Expr.eval, ha x hx, ha y hy]
                exact Nat.pow_lt_pow_right (by omega) (hbmono hx hy hxy)
        · refine .exp ?_ ?_
          · intro n hn
            simp only [Expr.eval]
            have ha2 : 2 ≤ a.eval n := by have := hage n hn; omega
            calc 2 ^ n ≤ 2 ^ b.eval n := Nat.pow_le_pow_right (by omega) (hbge n hn)
              _ ≤ a.eval n ^ b.eval n := Nat.pow_le_pow_left ha2 _
          · intro x hx y hy hxy
            simp only [Expr.eval]
            have hx2 : 2 ≤ x := hx
            have hax2 : 2 ≤ a.eval x := by have := hage x hx2; omega
            calc a.eval x ^ b.eval x
                < a.eval x ^ b.eval y := Nat.pow_lt_pow_right (by omega) (hbmono hx hy hxy)
              _ ≤ a.eval y ^ b.eval y := Nat.pow_le_pow_left (hamono hx hy hxy).le _
        · refine .exp ?_ ?_
          · intro n hn
            simp only [Expr.eval]
            have ha2 : 2 ≤ a.eval n := by
              have := hage n hn
              have h2n : 2 ≤ 2 ^ n := by
                calc 2 = 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            calc 2 ^ n ≤ 2 ^ b.eval n := Nat.pow_le_pow_right (by omega) (hbge n hn)
              _ ≤ a.eval n ^ b.eval n := Nat.pow_le_pow_left ha2 _
          · intro x hx y hy hxy
            simp only [Expr.eval]
            have hx2 : 2 ≤ x := hx
            have hax2 : 2 ≤ a.eval x := by
              have := hage x hx2
              have h2x : 2 ≤ 2 ^ x := by
                calc 2 = 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ x := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            calc a.eval x ^ b.eval x
                < a.eval x ^ b.eval y := Nat.pow_lt_pow_right (by omega) (hbmono hx hy hxy)
              _ ≤ a.eval y ^ b.eval y := Nat.pow_le_pow_left (hamono hx hy hxy).le _
      · have hbge_n : ∀ n, 2 ≤ n → n ≤ b.eval n := by
          intro n hn
          calc n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
            _ ≤ b.eval n := hbge n hn
        rcases iha with ⟨ka, ha⟩ | ⟨Pa, haeq, hage, hamono⟩ | ⟨hage, hamono⟩
        · by_cases hka0 : ka = 0
          · refine .const 0 (fun n hn => ?_)
            have hbn : 0 < b.eval n := by have := hbge_n n hn; omega
            simp [Expr.eval, ha n hn, hka0, Nat.zero_pow hbn]
          · by_cases hka1 : ka = 1
            · exact .const 1 (fun n hn => by simp [Expr.eval, ha n hn, hka1])
            · have hka2 : 2 ≤ ka := by omega
              refine .exp ?_ ?_
              · intro n hn
                simp only [Expr.eval, ha n hn]
                calc 2 ^ n ≤ 2 ^ b.eval n := Nat.pow_le_pow_right (by omega) (hbge_n n hn)
                  _ ≤ ka ^ b.eval n := Nat.pow_le_pow_left hka2 _
              · intro x hx y hy hxy
                simp only [Expr.eval, ha x hx, ha y hy]
                exact Nat.pow_lt_pow_right (by omega) (hbmono hx hy hxy)
        · refine .exp ?_ ?_
          · intro n hn
            simp only [Expr.eval]
            have ha2 : 2 ≤ a.eval n := by have := hage n hn; omega
            calc 2 ^ n ≤ 2 ^ b.eval n := Nat.pow_le_pow_right (by omega) (hbge_n n hn)
              _ ≤ a.eval n ^ b.eval n := Nat.pow_le_pow_left ha2 _
          · intro x hx y hy hxy
            simp only [Expr.eval]
            have hx2 : 2 ≤ x := hx
            have hax2 : 2 ≤ a.eval x := by have := hage x hx2; omega
            calc a.eval x ^ b.eval x
                < a.eval x ^ b.eval y := Nat.pow_lt_pow_right (by omega) (hbmono hx hy hxy)
              _ ≤ a.eval y ^ b.eval y := Nat.pow_le_pow_left (hamono hx hy hxy).le _
        · refine .exp ?_ ?_
          · intro n hn
            simp only [Expr.eval]
            have ha2 : 2 ≤ a.eval n := by
              have := hage n hn
              have h2n : 2 ≤ 2 ^ n := by
                calc 2 = 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            calc 2 ^ n ≤ 2 ^ b.eval n := Nat.pow_le_pow_right (by omega) (hbge_n n hn)
              _ ≤ a.eval n ^ b.eval n := Nat.pow_le_pow_left ha2 _
          · intro x hx y hy hxy
            simp only [Expr.eval]
            have hx2 : 2 ≤ x := hx
            have hax2 : 2 ≤ a.eval x := by
              have := hage x hx2
              have h2x : 2 ≤ 2 ^ x := by
                calc 2 = 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ x := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            calc a.eval x ^ b.eval x
                < a.eval x ^ b.eval y := Nat.pow_lt_pow_right (by omega) (hbmono hx hy hxy)
              _ ≤ a.eval y ^ b.eval y := Nat.pow_le_pow_left (hamono hx hy hxy).le _

private lemma poly_eval_modEq (P : Polynomial ℕ) (a b m : ℕ) (h : a ≡ b [MOD m]) :
    P.eval a ≡ P.eval b [MOD m] := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [Polynomial.eval_add]
      exact hp.add hq
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.ModEq.mul_left c (h.pow n)

theorem OMA.solution : type_of% @OMA.S_mo_338246.main := by
  rintro ⟨e, extras, hfin, hrange⟩
  rcases expr_classify e with ⟨k, hconst⟩ | ⟨P, heq, hge, hmono⟩ | ⟨hge, _⟩
  · have hfin_range : (Set.range e.eval).Finite := by
      have hsub : Set.range e.eval ⊆ {e.eval 0, e.eval 1, k} := by
        rintro _ ⟨n, rfl⟩
        rcases n with _ | _ | n
        · simp
        · simp
        · simp [hconst (n + 2) (by omega)]
      exact (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton k))).subset hsub
    have hinf_primes : {p : ℕ | p.Prime}.Infinite := Nat.infinite_setOf_prime
    have hsub_p : {p : ℕ | p.Prime} ⊆ Set.range e.eval := by
      rw [hrange]; exact Set.subset_union_left
    exact hinf_primes (hfin_range.subset hsub_p)
  · obtain ⟨B, hB⟩ := hfin.bddAbove
    let n₀ := max 2 (B + 1)
    have hn₀2 : 2 ≤ n₀ := le_max_left _ _
    have hge_n₀ : B < e.eval n₀ := by
      have := hge n₀ hn₀2
      have : B + 1 ≤ n₀ := le_max_right _ _
      omega
    have hmem_n₀ : e.eval n₀ ∈ {p : ℕ | p.Prime} ∪ extras := by
      rw [← hrange]; exact ⟨n₀, rfl⟩
    have hp : (e.eval n₀).Prime := by
      rcases hmem_n₀ with hp | hex
      · exact hp
      · exact absurd (hB hex) (by omega)
    let p := e.eval n₀
    have hp_pos : 0 < p := hp.pos
    let n₁ := n₀ + p
    have hn₁2 : 2 ≤ n₁ := by omega
    have hlt : e.eval n₀ < e.eval n₁ := hmono hn₀2 hn₁2 (by omega)
    have hmem_n₁ : e.eval n₁ ∈ {p : ℕ | p.Prime} ∪ extras := by
      rw [← hrange]; exact ⟨n₁, rfl⟩
    have hp1 : (e.eval n₁).Prime := by
      rcases hmem_n₁ with h | hex
      · exact h
      · exact absurd (hB hex) (by omega)
    have hmod : e.eval n₁ ≡ e.eval n₀ [MOD p] := by
      rw [heq n₁ hn₁2, heq n₀ hn₀2]
      apply poly_eval_modEq
      show (n₀ + p) % p = n₀ % p
      simp
    have hdvd : p ∣ e.eval n₁ := by
      have h0 : e.eval n₁ % p = 0 := by
        rw [hmod]
        exact Nat.mod_self p
      exact Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hp1).mp hdvd with h1 | heq_p
    · exact hp.ne_one h1
    · omega
  · let P : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31}
    have hP_sub : P ⊆ (Finset.range 5).image e.eval := by
      intro p hp_mem
      have hprime : p.Prime := by
        fin_cases hp_mem <;> norm_num
      have hlt32 : p < 32 := by
        fin_cases hp_mem <;> norm_num
      have hmem : p ∈ Set.range e.eval := by
        rw [hrange]; exact Or.inl hprime
      obtain ⟨k, hk⟩ := hmem
      refine Finset.mem_image.mpr ⟨k, ?_, hk⟩
      rw [Finset.mem_range]
      by_contra hge5
      push_neg at hge5
      have hk2 : 2 ≤ k := by omega
      have h2k : 32 ≤ 2 ^ k := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge5
      have := hge k hk2
      omega
    have hcard := Finset.card_le_card hP_sub
    have himg := Finset.card_image_le (f := e.eval) (s := Finset.range 5)
    have hPcard : P.card = 11 := by decide
    have hr5 : (Finset.range 5).card = 5 := Finset.card_range 5
    omega
