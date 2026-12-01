import OMAStatements.S_mo_384366

open OMA.S_mo_384366

private lemma proper_symm {f g : Form} (h : proper f g) : proper g f := by
  rcases f with ⟨a, b, c⟩
  rcases g with ⟨a', b', c'⟩
  rcases h with ⟨p, q, r, s, hdet, h1, h2, h3⟩
  refine ⟨s, -q, -r, p, by linarith, ?_, ?_, ?_⟩
  · simp only [value] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
    linear_combination -a * (p * s - q * r + 1) * hdet
  · simp only [value] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
    linear_combination -b * (p * s - q * r + 1) * hdet
  · simp only [value] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
    linear_combination -c * (p * s - q * r + 1) * hdet

private lemma proper_trans {f g h : Form} (h1 : proper f g) (h2 : proper g h) : proper f h := by
  rcases f with ⟨a, b, c⟩
  rcases g with ⟨a', b', c'⟩
  rcases h with ⟨a'', b'', c''⟩
  rcases h1 with ⟨p₁, q₁, r₁, s₁, hd1, ha1, hb1, hc1⟩
  rcases h2 with ⟨p₂, q₂, r₂, s₂, hd2, ha2, hb2, hc2⟩
  refine ⟨p₁ * p₂ + q₁ * r₂, p₁ * q₂ + q₁ * s₂, r₁ * p₂ + s₁ * r₂, r₁ * q₂ + s₁ * s₂, ?_, ?_, ?_, ?_⟩
  · linear_combination (p₂ * s₂ - q₂ * r₂) * hd1 + hd2
  · simp only [value] at ha1 hb1 hc1 ha2 hb2 hc2 ⊢
    rw [ha2, ha1, hb1, hc1]; ring
  · simp only [value] at ha1 hb1 hc1 ha2 hb2 hc2 ⊢
    rw [hb2, ha1, hb1, hc1]; ring
  · simp only [value] at ha1 hb1 hc1 ha2 hb2 hc2 ⊢
    rw [hc2, ha1, hb1, hc1]; ring

private lemma proper_conj {a b c a' b' c' : ℤ}
    (h : proper (a, b, c) (a', b', c')) : proper (a, -b, c) (a', -b', c') := by
  rcases h with ⟨p, q, r, s, hdet, h1, h2, h3⟩
  refine ⟨p, -q, -r, s, by linarith, ?_, ?_, ?_⟩
  · simp only [value] at h1 ⊢; linarith
  · simp only [value] at h2 ⊢; linarith
  · simp only [value] at h3 ⊢; linarith

private lemma proper_disc {f g : Form} (h : proper f g) :
    g.2.1 ^ 2 - 4 * g.1 * g.2.2 = f.2.1 ^ 2 - 4 * f.1 * f.2.2 := by
  rcases f with ⟨a, b, c⟩
  rcases g with ⟨a', b', c'⟩
  rcases h with ⟨p, q, r, s, hdet, h1, h2, h3⟩
  simp only [value] at h1 h2 h3 ⊢
  rw [h1, h2, h3]
  linear_combination (b ^ 2 - 4 * a * c) * (p * s - q * r + 1) * hdet

private lemma pos_def_14_8_29 (x y : ℤ) (h : x ≠ 0 ∨ y ≠ 0) : 0 < value (14, 8, 29) x y := by
  simp only [value]
  have hid : 14 * (14 * x ^ 2 + 8 * x * y + 29 * y ^ 2) = (14 * x + 4 * y) ^ 2 + 390 * y ^ 2 := by ring
  rcases h with hx | hy
  · by_cases hy0 : y = 0
    · subst hy0; nlinarith [sq_pos_of_ne_zero hx]
    · nlinarith [sq_nonneg (14 * x + 4 * y), sq_pos_of_ne_zero hy0]
  · nlinarith [sq_nonneg (14 * x + 4 * y), sq_pos_of_ne_zero hy]

private lemma not_proper_14_8_29_conj : ¬ proper (14, 8, 29) (14, -8, 29) := by
  rintro ⟨p, q, r, s, hdet, h1, h2, _⟩
  simp only [value] at h1 h2
  have hid : 14 * (14 * p ^ 2 + 8 * p * r + 29 * r ^ 2) = (14 * p + 4 * r) ^ 2 + 390 * r ^ 2 := by ring
  have hr : r = 0 := by nlinarith [sq_nonneg (14 * p + 4 * r)]
  subst hr
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero] at hdet h1 h2
  have h28 : 28 * (p * q) = -16 := by linarith
  omega

private def pv16 (v : ℕ) : Bool :=
  v == 2 || v == 3 || v == 5 || v == 11 || v == 13 || v == 14

private def pv25 (v : ℕ) : Bool :=
  v == 1 || v == 4 || v == 6 || v == 9 || v == 10 || v == 11 ||
  v == 14 || v == 15 || v == 16 || v == 19 || v == 21 || v == 24

private def pv13 (v : ℕ) : Bool :=
  v == 0 || v == 1 || v == 3 || v == 4 || v == 9 || v == 10 || v == 12

private def pv9 (v : ℕ) : Bool :=
  v == 2 || v == 5 || v == 6 || v == 8

private lemma pv16_check :
    ∀ a b : Fin 16, ¬ (a.val % 2 = 0 ∧ b.val % 2 = 0) →
      pv16 ((14 * a.val * a.val + 8 * a.val * b.val + 29 * b.val * b.val) % 16) = true := by
  decide +kernel

private lemma pv25_check :
    ∀ a b : Fin 25, ¬ (a.val % 5 = 0 ∧ b.val % 5 = 0) →
      pv25 ((14 * a.val * a.val + 8 * a.val * b.val + 29 * b.val * b.val) % 25) = true := by
  decide +kernel

private lemma pv13_check :
    ∀ a b : Fin 13, ¬ (a.val % 13 = 0 ∧ b.val % 13 = 0) →
      pv13 ((14 * a.val * a.val + 8 * a.val * b.val + 29 * b.val * b.val) % 13) = true := by
  decide +kernel

private lemma pv9_check :
    ∀ a b : Fin 9, ¬ (a.val % 3 = 0 ∧ b.val % 3 = 0) →
      pv9 ((14 * a.val * a.val + 8 * a.val * b.val + 29 * b.val * b.val) % 9) = true := by
  decide +kernel

private lemma prim_mod_val {M d : ℕ} (hM : 0 < M) (hd : 2 ≤ d) (hdM : d ∣ M)
    (pv : ℕ → Bool)
    (hchk : ∀ a b : Fin M, ¬ (a.val % d = 0 ∧ b.val % d = 0) →
      pv ((14 * a.val * a.val + 8 * a.val * b.val + 29 * b.val * b.val) % M) = true)
    {p r : ℤ} (hcop : ∃ s q : ℤ, p * s - q * r = 1) :
    pv ((value (14, 8, 29) p r % (M : ℤ)).toNat) = true := by
  have hMpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hp0 : 0 ≤ p % (M : ℤ) := Int.emod_nonneg p hMpos.ne'
  have hr0 : 0 ≤ r % (M : ℤ) := Int.emod_nonneg r hMpos.ne'
  have hplt : (p % (M : ℤ)).toNat < M := by
    have := Int.emod_lt_of_pos p hMpos
    omega
  have hrlt : (r % (M : ℤ)).toNat < M := by
    have := Int.emod_lt_of_pos r hMpos
    omega
  set a := (p % (M : ℤ)).toNat
  set b := (r % (M : ℤ)).toNat
  have ha_eq : (a : ℤ) = p % (M : ℤ) := Int.toNat_of_nonneg hp0
  have hb_eq : (b : ℤ) = r % (M : ℤ) := Int.toNat_of_nonneg hr0
  have hnot : ¬ (a % d = 0 ∧ b % d = 0) := by
    rintro ⟨had, hbd⟩
    obtain ⟨s, q, hdet⟩ := hcop
    have hdM_Z : (d : ℤ) ∣ (M : ℤ) := by exact_mod_cast hdM
    have hdp : (d : ℤ) ∣ p := by
      have h1 : (d : ℤ) ∣ p % (M : ℤ) := by
        rw [← ha_eq]; exact_mod_cast Nat.dvd_of_mod_eq_zero had
      have h2 : p % (d : ℤ) = (p % (M : ℤ)) % (d : ℤ) := (Int.emod_emod_of_dvd p hdM_Z).symm
      exact Int.dvd_of_emod_eq_zero (by rw [h2, Int.emod_eq_zero_of_dvd h1])
    have hdr : (d : ℤ) ∣ r := by
      have h1 : (d : ℤ) ∣ r % (M : ℤ) := by
        rw [← hb_eq]; exact_mod_cast Nat.dvd_of_mod_eq_zero hbd
      have h2 : r % (d : ℤ) = (r % (M : ℤ)) % (d : ℤ) := (Int.emod_emod_of_dvd r hdM_Z).symm
      exact Int.dvd_of_emod_eq_zero (by rw [h2, Int.emod_eq_zero_of_dvd h1])
    have hd1 : (d : ℤ) ∣ 1 := by
      rw [← hdet]
      exact dvd_sub (dvd_mul_of_dvd_left hdp s) (dvd_mul_of_dvd_right hdr q)
    have hle : (d : ℤ) ≤ 1 := Int.le_of_dvd (by omega) hd1
    omega
  have hmod_eq : (value (14, 8, 29) p r % (M : ℤ)).toNat =
      (14 * a * a + 8 * a * b + 29 * b * b) % M := by
    have hpa : p ≡ (a : ℤ) [ZMOD (M : ℤ)] := by rw [ha_eq]; exact (Int.mod_modEq p M).symm
    have hrb : r ≡ (b : ℤ) [ZMOD (M : ℤ)] := by rw [hb_eq]; exact (Int.mod_modEq r M).symm
    have hZ : value (14, 8, 29) p r ≡ ((14 * a * a + 8 * a * b + 29 * b * b : ℕ) : ℤ) [ZMOD (M : ℤ)] := by
      simp only [value, sq]
      push_cast
      have t1 : (14 : ℤ) * (p * p) ≡ 14 * (a : ℤ) * (a : ℤ) [ZMOD (M : ℤ)] := by
        simpa [mul_assoc] using (hpa.mul hpa).mul_left 14
      have t2 : (8 : ℤ) * p * r ≡ 8 * (a : ℤ) * (b : ℤ) [ZMOD (M : ℤ)] :=
        (hpa.mul_left 8).mul hrb
      have t3 : (29 : ℤ) * (r * r) ≡ 29 * (b : ℤ) * (b : ℤ) [ZMOD (M : ℤ)] := by
        simpa [mul_assoc] using (hrb.mul hrb).mul_left 29
      exact (t1.add t2).add t3
    change value (14, 8, 29) p r % (M : ℤ) =
        ((14 * a * a + 8 * a * b + 29 * b * b : ℕ) : ℤ) % (M : ℤ) at hZ
    rw [hZ, ← Int.natCast_emod, Int.toNat_natCast]
  rw [hmod_eq]
  exact hchk ⟨a, hplt⟩ ⟨b, hrlt⟩ hnot

private def hasSolMod (M : ℕ) (pv : ℕ → Bool) (c : ℕ) : Bool :=
  let q := 1560 / c
  (List.range M).any fun a =>
    pv a && pv ((a * c) % M) &&
    (List.range M).any fun m => (4 * a * a) % M == (m * m * c + q) % M

private def allBadDivsKilled : Bool :=
  ((List.range 1561).filter (fun c => 0 < c && 1560 % c == 0 && c != 390)).all fun c =>
    !(hasSolMod 16 pv16 c && hasSolMod 25 pv25 c && hasSolMod 13 pv13 c && hasSolMod 9 pv9 c)

private lemma allBadDivsKilled_true : allBadDivsKilled = true := by decide +kernel

private lemma hasSolMod_of_sol {M : ℕ} (hM : 0 < M) (pv : ℕ → Bool) {a m c : ℤ}
    (hc_pos : 0 < c) (hdisk : c * (4 * a ^ 2 - m ^ 2 * c) = 1560)
    (hpa : pv ((a % (M : ℤ)).toNat) = true)
    (hpac : pv (((a * c) % (M : ℤ)).toNat) = true) :
    hasSolMod M pv c.toNat = true := by
  have hMpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  set aM := (a % (M : ℤ)).toNat
  set mM := (m % (M : ℤ)).toNat
  set cn := c.toNat
  have haM_lt : aM < M := by have := Int.emod_lt_of_pos a hMpos; have := Int.emod_nonneg a hMpos.ne'; omega
  have hmM_lt : mM < M := by have := Int.emod_lt_of_pos m hMpos; have := Int.emod_nonneg m hMpos.ne'; omega
  have hcn_eq : (cn : ℤ) = c := Int.toNat_of_nonneg hc_pos.le
  have hq_eq : ((1560 / cn : ℕ) : ℤ) = 4 * a ^ 2 - m ^ 2 * c := by
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hmul : c * ((1560 / cn : ℕ) : ℤ) = c * (4 * a ^ 2 - m ^ 2 * c) := by
      rw [hdisk, ← hcn_eq]
      have hdvd : cn ∣ 1560 := by
        refine ⟨(4 * a ^ 2 - m ^ 2 * c).toNat, ?_⟩
        have hnn : 0 ≤ 4 * a ^ 2 - m ^ 2 * c := by nlinarith
        zify
        rw [hcn_eq, Int.toNat_of_nonneg hnn]; exact hdisk.symm
      exact_mod_cast Nat.mul_div_cancel' hdvd
    exact mul_left_cancel₀ hc_ne hmul
  have ha_eq : (aM : ℤ) = a % (M : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a hMpos.ne')
  have hm_eq : (mM : ℤ) = m % (M : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg m hMpos.ne')
  have hac_mod : (aM * cn) % M = ((a * c) % (M : ℤ)).toNat := by
    have hZ : (((aM * cn : ℕ) : ℤ) % (M : ℤ)) = (a * c) % (M : ℤ) := by
      push_cast
      rw [ha_eq, hcn_eq, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [← Int.toNat_natCast ((aM * cn) % M), Int.natCast_emod, hZ]
  have hcong : (4 * aM * aM) % M = (mM * mM * cn + 1560 / cn) % M := by
    have h4 : 4 * a ^ 2 = m ^ 2 * c + ((1560 / cn : ℕ) : ℤ) := by linarith
    have hma : (aM : ℤ) ≡ a [ZMOD (M : ℤ)] := by rw [ha_eq]; exact Int.mod_modEq a M
    have hmm : (mM : ℤ) ≡ m [ZMOD (M : ℤ)] := by rw [hm_eq]; exact Int.mod_modEq m M
    have hZ : ((4 * aM * aM : ℕ) : ℤ) ≡ ((mM * mM * cn + 1560 / cn : ℕ) : ℤ) [ZMOD (M : ℤ)] := by
      push_cast
      have hL : (4 : ℤ) * (aM : ℤ) * (aM : ℤ) ≡ 4 * a ^ 2 [ZMOD (M : ℤ)] := by
        rw [sq]; simpa [mul_assoc] using (hma.mul hma).mul_left 4
      have hR : (mM : ℤ) * (mM : ℤ) * (cn : ℤ) + ((1560 / cn : ℕ) : ℤ) ≡
          m ^ 2 * c + ((1560 / cn : ℕ) : ℤ) [ZMOD (M : ℤ)] := by
        rw [sq, hcn_eq]
        exact ((hmm.mul hmm).mul_right c).add_right _
      exact hL.trans (h4 ▸ hR.symm)
    change (((4 * aM * aM : ℕ) : ℤ) % (M : ℤ)) =
        (((mM * mM * cn + 1560 / cn : ℕ) : ℤ) % (M : ℤ)) at hZ
    have hnat : ((4 * aM * aM % M : ℕ) : ℤ) = ((mM * mM * cn + 1560 / cn) % M : ℕ) := by
      simpa only [Int.natCast_emod] using hZ
    exact_mod_cast hnat
  unfold hasSolMod
  rw [List.any_eq_true]
  refine ⟨aM, List.mem_range.mpr haM_lt, ?_⟩
  simp only [Bool.and_eq_true, hpa, hac_mod, hpac, true_and, List.any_eq_true, List.mem_range,
    beq_iff_eq]
  exact ⟨mM, hmM_lt, hcong⟩

private lemma not_nice_14_8_29 : ¬ nice (14, 8, 29) := by
  rintro ⟨a, m, c, hprop⟩
  have hdisc := proper_disc hprop
  dsimp only at hdisc
  have hdisk : c * (4 * a ^ 2 - m ^ 2 * c) = 1560 := by linarith
  rcases hprop with ⟨p, q, r, s, hdet, ha_eq, hb_eq, hac_eq⟩
  dsimp only at ha_eq hb_eq hac_eq
  have hpr_ne : p ≠ 0 ∨ r ≠ 0 := by
    by_contra h; push Not at h; rw [h.1, h.2] at hdet; norm_num at hdet
  have hqs_ne : q ≠ 0 ∨ s ≠ 0 := by
    by_contra h; push Not at h; rw [h.1, h.2] at hdet; norm_num at hdet
  have ha_pos : 0 < a := ha_eq ▸ pos_def_14_8_29 p r hpr_ne
  have hac_pos : 0 < a * c := hac_eq ▸ pos_def_14_8_29 q s hqs_ne
  have hc_pos : 0 < c := by nlinarith
  by_cases hc390 : c = 390
  · subst hc390
    have h4 : 4 * a ^ 2 - 390 * m ^ 2 = 4 := by linarith
    have hm_even : 2 ∣ m := by
      have : (2 : ℤ) ∣ m ^ 2 := by
        have h2 : (2 : ℤ) ∣ 390 * m ^ 2 := ⟨2 * a ^ 2 - 2, by linarith⟩
        omega
      exact Int.prime_two.dvd_of_dvd_pow this
    obtain ⟨k, rfl⟩ := hm_even
    have hpell : a ^ 2 - 390 * k ^ 2 = 1 := by linarith
    have hprop' : proper (14, 8, 29) (a, 780 * k, 390 * a) :=
      ⟨p, q, r, s, hdet, ha_eq, by linarith, by linarith⟩
    have hinv : proper (a, 780 * k, 390 * a) (a, -(780 * k), 390 * a) := by
      refine ⟨a, -(390 * k), -k, a, by linarith, ?_, ?_, ?_⟩
      · simp only [value]; linear_combination -a * hpell
      · linear_combination 780 * k * hpell
      · simp only [value]; linear_combination -390 * a * hpell
    have hconj : proper (14, -8, 29) (a, -(780 * k), 390 * a) := proper_conj hprop'
    exact not_proper_14_8_29_conj (proper_trans (proper_trans hprop' hinv) (proper_symm hconj))
  · have hcop1 : ∃ s' q' : ℤ, p * s' - q' * r = 1 := ⟨s, q, hdet⟩
    have hcop2 : ∃ s' q' : ℤ, q * s' - q' * s = 1 := ⟨-r, -p, by linarith⟩
    have ha16 : pv16 ((a % 16).toNat) = true := by
      rw [ha_eq]; exact prim_mod_val (M := 16) (d := 2) (by omega) (by omega) ⟨8, rfl⟩ pv16 pv16_check hcop1
    have hac16 : pv16 (((a * c) % 16).toNat) = true := by
      rw [hac_eq]; exact prim_mod_val (M := 16) (d := 2) (by omega) (by omega) ⟨8, rfl⟩ pv16 pv16_check hcop2
    have ha25 : pv25 ((a % 25).toNat) = true := by
      rw [ha_eq]; exact prim_mod_val (M := 25) (d := 5) (by omega) (by omega) ⟨5, rfl⟩ pv25 pv25_check hcop1
    have hac25 : pv25 (((a * c) % 25).toNat) = true := by
      rw [hac_eq]; exact prim_mod_val (M := 25) (d := 5) (by omega) (by omega) ⟨5, rfl⟩ pv25 pv25_check hcop2
    have ha13 : pv13 ((a % 13).toNat) = true := by
      rw [ha_eq]; exact prim_mod_val (M := 13) (d := 13) (by omega) (by omega) ⟨1, rfl⟩ pv13 pv13_check hcop1
    have hac13 : pv13 (((a * c) % 13).toNat) = true := by
      rw [hac_eq]; exact prim_mod_val (M := 13) (d := 13) (by omega) (by omega) ⟨1, rfl⟩ pv13 pv13_check hcop2
    have ha9 : pv9 ((a % 9).toNat) = true := by
      rw [ha_eq]; exact prim_mod_val (M := 9) (d := 3) (by omega) (by omega) ⟨3, rfl⟩ pv9 pv9_check hcop1
    have hac9 : pv9 (((a * c) % 9).toNat) = true := by
      rw [hac_eq]; exact prim_mod_val (M := 9) (d := 3) (by omega) (by omega) ⟨3, rfl⟩ pv9 pv9_check hcop2
    have hs16 := hasSolMod_of_sol (M := 16) (by omega) pv16 hc_pos hdisk ha16 hac16
    have hs25 := hasSolMod_of_sol (M := 25) (by omega) pv25 hc_pos hdisk ha25 hac25
    have hs13 := hasSolMod_of_sol (M := 13) (by omega) pv13 hc_pos hdisk ha13 hac13
    have hs9 := hasSolMod_of_sol (M := 9) (by omega) pv9 hc_pos hdisk ha9 hac9
    have hall := allBadDivsKilled_true
    unfold allBadDivsKilled at hall
    rw [List.all_eq_true] at hall
    have hcn_mem : c.toNat ∈ (List.range 1561).filter (fun c => 0 < c && 1560 % c == 0 && c != 390) := by
      rw [List.mem_filter, List.mem_range]
      have hq_pos : 0 < 4 * a ^ 2 - m ^ 2 * c := by nlinarith
      have hc_le : c ≤ 1560 := by nlinarith
      have hcn_eq : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc_pos.le
      have hdvd : c.toNat ∣ 1560 := by
        refine ⟨(4 * a ^ 2 - m ^ 2 * c).toNat, ?_⟩
        zify
        rw [hcn_eq, Int.toNat_of_nonneg hq_pos.le]; exact hdisk.symm
      refine ⟨by omega, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq]
      exact ⟨⟨by omega, Nat.mod_eq_zero_of_dvd hdvd⟩, by omega⟩
    have hkill := hall c.toNat hcn_mem
    simp [hs16, hs25, hs13, hs9] at hkill

private lemma orderFour_14_8_29 : orderFour (14, 8, 29) := by
  refine ⟨29, -1168, 406, ⟨-443, -11, by norm_num⟩, ?_, ?_, ?_⟩
  · refine ⟨0, 1, -1, 20, by norm_num, ?_, ?_, ?_⟩ <;> simp [value]
  · refine ⟨-29, -20, -42, -29, by norm_num, ?_, ?_, ?_⟩ <;> simp [value]
  · rintro ⟨x, y, hxy⟩
    simp only [value] at hxy
    have hid : 29 ^ 2 * x ^ 2 + -1168 * x * y + 406 * y ^ 2 =
        10 * (7 * x - 5 * y) ^ 2 + 39 * (3 * x - 2 * y) ^ 2 := by ring
    rw [hid] at hxy
    have hX : (7 * x - 5 * y) = 0 := by nlinarith [sq_nonneg (3 * x - 2 * y)]
    have hY : (3 * x - 2 * y) = 0 := by nlinarith [sq_nonneg (7 * x - 5 * y)]
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_384366.main := by
  refine ⟨orderFour_14_8_29, not_nice_14_8_29, (14, -8, 29), ?_, ?_, not_proper_14_8_29_conj, ?_⟩
  · intro x y h
    have h' : x ≠ 0 ∨ -y ≠ 0 := by rcases h with h | h <;> [exact Or.inl h; exact Or.inr (by omega)]
    have hpos := pos_def_14_8_29 x (-y) h'
    simp only [value] at hpos ⊢
    linarith
  · refine ⟨29, 1168, 406, ⟨-443, 11, by norm_num⟩, ?_, ?_, ?_⟩
    · refine ⟨0, -1, 1, 20, by norm_num, ?_, ?_, ?_⟩ <;> simp [value]
    · refine ⟨-29, 20, 42, -29, by norm_num, ?_, ?_, ?_⟩ <;> simp [value]
    · rintro ⟨x, y, hxy⟩
      simp only [value] at hxy
      have hid : 29 ^ 2 * x ^ 2 + 1168 * x * y + 406 * y ^ 2 =
          10 * (7 * x + 5 * y) ^ 2 + 39 * (3 * x + 2 * y) ^ 2 := by ring
      rw [hid] at hxy
      have hX : (7 * x + 5 * y) = 0 := by nlinarith [sq_nonneg (3 * x + 2 * y)]
      have hY : (3 * x + 2 * y) = 0 := by nlinarith [sq_nonneg (7 * x + 5 * y)]
      nlinarith
  · rintro ⟨a, m, c, hprop⟩
    apply not_nice_14_8_29
    refine ⟨a, -m, c, ?_⟩
    have h := proper_conj hprop
    simpa [neg_mul] using h
