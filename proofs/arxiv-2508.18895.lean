import OMAStatements.S_arxiv_2508_18895

open OMA.S_arxiv_2508_18895 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2508_18895.main := by
  intro p q hp hq hpq r s hr hs
  have hp0 : (0 : ℤ) < p := by linarith
  have hq0 : (0 : ℤ) < q := by linarith
  have key : ∀ a1 a2 : ℤ, conformalWeight p q a1 a2 = conformalWeight p q r s ↔
      (q * a1 - p * a2) ^ 2 = (q * r - p * s) ^ 2 := by
    intro a1 a2
    unfold conformalWeight
    have hpq' : (4 * (p : ℚ) * (q : ℚ)) ≠ 0 := by
      have h1 : (0 : ℚ) < p := by exact_mod_cast hp0
      have h2 : (0 : ℚ) < q := by exact_mod_cast hq0
      positivity
    rw [div_left_inj' hpq', sub_left_inj]
    norm_cast
  obtain ⟨m, hm0, hm2⟩ : ∃ m : ℤ, 0 ≤ m ∧ m ^ 2 = (q * r - p * s) ^ 2 :=
    ⟨|q * r - p * s|, abs_nonneg _, sq_abs _⟩
  obtain ⟨u, v, huv⟩ := hpq
  obtain ⟨t, ht0, htq, K, hK⟩ : ∃ t : ℤ, 0 ≤ t ∧ t < q ∧ ∃ K : ℤ, m + p * t = q * K :=
    ⟨(-(m * u)) % q, Int.emod_nonneg _ hq0.ne', Int.emod_lt_of_pos _ hq0,
      m * v - p * ((-(m * u)) / q), by rw [Int.emod_def]; linear_combination (-m) * huv⟩
  obtain ⟨a2, ha2l, ha2u, k, hk⟩ : ∃ a2 : ℤ, 1 ≤ a2 ∧ a2 ≤ q ∧ ∃ k : ℤ, m + p * a2 = q * k := by
    rcases eq_or_lt_of_le ht0 with h0 | h0
    · refine ⟨q, by linarith, le_refl _, K + p, ?_⟩
      rw [← h0] at hK
      linear_combination hK
    · exact ⟨t, by linarith, le_of_lt htq, K, hK⟩
  have hk1 : 1 ≤ k := by
    by_contra h
    have hk0 : k ≤ 0 := by omega
    have h1 : 2 ≤ p * a2 := by nlinarith
    have h2 : q * k ≤ 0 := by nlinarith
    linarith
  have hqp : IsCoprime q p := ⟨v, u, by linarith⟩
  refine ⟨(k, a2), ⟨hk1, ha2l, ha2u, by show p * a2 ≤ q * k; linarith, ?_⟩, ?_⟩
  · show conformalWeight p q k a2 = conformalWeight p q r s
    rw [key]
    have h : q * k - p * a2 = m := by linarith
    rw [h, hm2]
  · rintro ⟨b1, b2⟩ ⟨hb1, hb2, hb3, hb4, hb5⟩
    have hb1' : 1 ≤ b1 := hb1
    have hb2' : 1 ≤ b2 := hb2
    have hb3' : b2 ≤ q := hb3
    have hb4' : p * b2 ≤ q * b1 := hb4
    have hb5' : conformalWeight p q b1 b2 = conformalWeight p q r s := hb5
    rw [key, ← hm2] at hb5'
    have hbm : q * b1 - p * b2 = m := by
      have h := (sq_eq_sq_iff_abs_eq_abs _ _).1 hb5'
      rwa [abs_of_nonneg (by linarith), abs_of_nonneg hm0] at h
    have heq : q * (b1 - k) = p * (b2 - a2) := by linear_combination hbm + hk
    have hdvd : q ∣ b2 - a2 := hqp.dvd_of_dvd_mul_left (Dvd.intro _ heq)
    have habs : |b2 - a2| < q := by
      rw [abs_lt]; constructor <;> linarith
    have hz : b2 - a2 = 0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
    have hz1 : q * (b1 - k) = 0 := by rw [heq, hz, mul_zero]
    have hz2 : b1 - k = 0 := (mul_eq_zero.1 hz1).resolve_left hq0.ne'
    have e1 : b1 = k := by linarith
    have e2 : b2 = a2 := by linarith
    rw [e1, e2]
