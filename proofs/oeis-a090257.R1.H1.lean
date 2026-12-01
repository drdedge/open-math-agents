import OMAReductions.R_oeis_a090257_R1

open OMA.S_oeis_a090257

private lemma inv (n : ℕ) (hn : 1 ≤ n) :
    (s n).1 % 3 = 2 ∧ 11 ≤ (s n).1 ∧ (1 < n → 9 ∣ (s n).2) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨by decide, by decide, by omega⟩
    | succ m =>
      obtain ⟨hmod, hge, _⟩ := ih (by omega)
      simp only [s]
      set c := (s (m + 1)).1
      set S : Set ℕ := {k : ℕ | 0 < k ∧ IsSquare k ∧
        (c * 10 ^ (Nat.digits 10 k).length + k).Prime}
      set k := sInf S
      have h10 : 10 ^ (Nat.digits 10 k).length % 3 = 1 := by
        rw [Nat.pow_mod]; norm_num
      by_cases hne : S.Nonempty
      · have hk : k ∈ S := Nat.sInf_mem hne
        rcases hk with ⟨hk_pos, ⟨r, hr⟩, hprime⟩
        have hlen : 1 ≤ (Nat.digits 10 k).length := by
          have hne_d : Nat.digits 10 k ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hk_pos.ne'
          exact List.length_pos_iff.mpr hne_d
        have hpow10 : 10 ≤ 10 ^ (Nat.digits 10 k).length := by
          calc 10 = 10 ^ 1 := by norm_num
            _ ≤ 10 ^ (Nat.digits 10 k).length := Nat.pow_le_pow_right (by decide) hlen
        have hbig : 11 ≤ c * 10 ^ (Nat.digits 10 k).length + k := by nlinarith
        have h3r : 3 ∣ r := by
          by_contra hnr
          have hkm : k % 3 = 1 := by
            rw [hr, Nat.mul_mod]
            have : r % 3 = 1 ∨ r % 3 = 2 := by omega
            rcases this with h | h <;> simp [h]
          have hpm : (c * 10 ^ (Nat.digits 10 k).length + k) % 3 = 0 := by
            rw [Nat.add_mod, Nat.mul_mod, hmod, h10, hkm]
          have h3p : 3 ∣ c * 10 ^ (Nat.digits 10 k).length + k := Nat.dvd_of_mod_eq_zero hpm
          rcases (Nat.dvd_prime hprime).mp h3p with h1 | h2 <;> omega
        have h9k : 9 ∣ k := by
          rcases h3r with ⟨t, rfl⟩
          exact ⟨t * t, by rw [hr]; ring⟩
        have hkm0 : k % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 3 ∣ 9) h9k)
        have hnew_mod : (c * 10 ^ (Nat.digits 10 k).length + k) % 3 = 2 := by
          rw [Nat.add_mod, Nat.mul_mod, hmod, h10, hkm0]
        exact ⟨hnew_mod, hbig, fun _ => h9k⟩
      · have hempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        have hk0 : k = 0 := by simp [k, hempty]
        simp only [hk0, Nat.digits_zero, List.length_nil, pow_zero, mul_one, add_zero]
        exact ⟨hmod, hge, fun _ => dvd_zero 9⟩

theorem OMA.solution : OMA.R_oeis_a090257_R1.H1 := by
  intro n hn
  exact (inv n (by omega)).2.2 hn
