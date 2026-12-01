import OMAStatements.S_mo_416255

open OMA.S_mo_416255

private lemma one_sub_pow_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m : ℕ} (hm : 1 ≤ m) :
    0 < 1 - q ^ m := by
  have : q ^ m < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  linarith

private lemma qint_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m : ℕ} (hm : 1 ≤ m) :
    0 < qint q m :=
  div_pos (one_sub_pow_pos hq0 hq1 hm) (by linarith)

private lemma qfact_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    0 < qfact q m :=
  Finset.prod_pos fun l hl => qint_pos hq0 hq1 (Finset.mem_Icc.mp hl).1

private lemma phi_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    0 < phi q n :=
  Finset.prod_pos fun m _ => qfact_pos hq0 hq1 m

private lemma phi_succ (q : ℝ) (n : ℕ) : phi q (n + 1) = phi q n * qfact q n := by
  unfold phi
  rw [Finset.prod_range_succ]

private lemma prod_Icc_succ {α : Type*} [CommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∏ i ∈ Finset.Icc 1 (n + 1), f i = (∏ i ∈ Finset.Icc 1 n, f i) * f (n + 1) := by
  have h : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
  rw [h, Finset.prod_insert hnot, mul_comm]

private lemma prod_telescope {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m t : ℕ) (hm : 1 ≤ m) :
    ∏ k ∈ Finset.Icc 1 t, (1 - q ^ (m + k)) / (1 - q ^ (m + k - 1)) =
      (1 - q ^ (m + t)) / (1 - q ^ m) := by
  induction t with
  | zero =>
    simp [div_self (one_sub_pow_pos hq0 hq1 hm).ne']
  | succ t ih =>
    rw [prod_Icc_succ, ih]
    have hsub : m + (t + 1) - 1 = m + t := by omega
    rw [hsub]
    have hpos : 1 - q ^ (m + t) ≠ 0 := (one_sub_pow_pos hq0 hq1 (by omega)).ne'
    have hpos0 : 1 - q ^ m ≠ 0 := (one_sub_pow_pos hq0 hq1 hm).ne'
    field_simp

private lemma qfact_ratio {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a s : ℕ) :
    ∏ j ∈ Finset.Icc 1 s, qint q (a + j) = qfact q (a + s) / qfact q a := by
  induction s with
  | zero =>
    simp [div_self (qfact_pos hq0 hq1 a).ne']
  | succ s ih =>
    rw [prod_Icc_succ, ih]
    have hq : qfact q (a + (s + 1)) = qfact q (a + s) * qint q (a + s + 1) := by
      unfold qfact
      rw [show a + (s + 1) = (a + s) + 1 by omega, prod_Icc_succ]
    rw [hq, show a + (s + 1) = a + s + 1 by omega]
    have hpos : qfact q a ≠ 0 := (qfact_pos hq0 hq1 a).ne'
    field_simp

theorem OMA.solution : type_of% @OMA.S_mo_416255.main := by
  intro q hq0 hq1 r s t
  induction r with
  | zero =>
    unfold box
    have hIcc0 : Finset.Icc 1 0 = ∅ := by decide
    rw [hIcc0, Finset.prod_empty, zero_add, zero_add]
    have hphi0 : phi q 0 = 1 := rfl
    rw [hphi0]
    have hp1 := (phi_pos hq0 hq1 s).ne'
    have hp2 := (phi_pos hq0 hq1 t).ne'
    have hp3 := (phi_pos hq0 hq1 (s + t)).ne'
    field_simp
  | succ r ih =>
    have hbox : box q (r + 1) s t = box q r s t *
        ∏ j ∈ Finset.Icc 1 s, ∏ k ∈ Finset.Icc 1 t,
          (1 - q ^ (r + 1 + j + k - 1)) / (1 - q ^ (r + 1 + j + k - 2)) := by
      unfold box
      exact prod_Icc_succ _ r
    rw [hbox, ih]
    have hinner : ∏ j ∈ Finset.Icc 1 s, ∏ k ∈ Finset.Icc 1 t,
        (1 - q ^ (r + 1 + j + k - 1)) / (1 - q ^ (r + 1 + j + k - 2)) =
        (qfact q (r + s + t) / qfact q (r + t)) / (qfact q (r + s) / qfact q r) := by
      have h1 : ∀ j ∈ Finset.Icc 1 s,
          ∏ k ∈ Finset.Icc 1 t, (1 - q ^ (r + 1 + j + k - 1)) / (1 - q ^ (r + 1 + j + k - 2)) =
          qint q (r + t + j) / qint q (r + j) := by
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hrew : ∀ k ∈ Finset.Icc 1 t,
            (1 - q ^ (r + 1 + j + k - 1)) / (1 - q ^ (r + 1 + j + k - 2)) =
            (1 - q ^ ((r + j) + k)) / (1 - q ^ ((r + j) + k - 1)) := by
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          rw [show r + 1 + j + k - 1 = (r + j) + k by omega,
              show r + 1 + j + k - 2 = (r + j) + k - 1 by omega]
        rw [Finset.prod_congr rfl hrew, prod_telescope hq0 hq1 (r + j) t (by omega)]
        unfold qint
        have h1q : 1 - q ≠ 0 := by linarith
        have hadd : r + j + t = r + t + j := by omega
        rw [hadd]
        field_simp
      rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib,
          qfact_ratio hq0 hq1 (r + t) s, qfact_ratio hq0 hq1 r s,
          show r + t + s = r + s + t by omega]
    rw [hinner]
    rw [show r + 1 + s + t = (r + s + t) + 1 by omega,
        show r + 1 + s = (r + s) + 1 by omega,
        show r + 1 + t = (r + t) + 1 by omega,
        phi_succ, phi_succ, phi_succ, phi_succ]
    have h1 := (phi_pos hq0 hq1 (r + s + t)).ne'
    have h2 := (phi_pos hq0 hq1 r).ne'
    have h3 := (phi_pos hq0 hq1 s).ne'
    have h4 := (phi_pos hq0 hq1 t).ne'
    have h5 := (phi_pos hq0 hq1 (r + s)).ne'
    have h6 := (phi_pos hq0 hq1 (r + t)).ne'
    have h7 := (phi_pos hq0 hq1 (s + t)).ne'
    have h8 := (qfact_pos hq0 hq1 (r + s + t)).ne'
    have h9 := (qfact_pos hq0 hq1 r).ne'
    have h10 := (qfact_pos hq0 hq1 (r + s)).ne'
    have h11 := (qfact_pos hq0 hq1 (r + t)).ne'
    field_simp
