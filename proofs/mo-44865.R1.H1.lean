import OMAReductions.R_mo_44865_R1

private lemma prod_divisors_sq {n : ℕ} (hn : 1 ≤ n) :
    OMA.S_mo_44865.p n ^ 2 = n ^ OMA.S_mo_44865.d n := by
  have hn0 : n ≠ 0 := by omega
  have hrev : (∏ k ∈ n.divisors, n / k) = OMA.S_mo_44865.p n := by
    unfold OMA.S_mo_44865.p
    refine Finset.prod_bij (fun k _ => n / k) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k hk
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hk), hn0⟩
    · intro a ha b hb hab
      have hda := Nat.dvd_of_mem_divisors ha
      have hdb := Nat.dvd_of_mem_divisors hb
      have h1 : n / (n / a) = a := Nat.div_div_self hda hn0
      have h2 : n / (n / b) = b := Nat.div_div_self hdb hn0
      rw [← h1, ← h2, hab]
    · intro k hk
      refine ⟨n / k, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hk), hn0⟩, ?_⟩
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hk) hn0
  calc
    OMA.S_mo_44865.p n ^ 2 = OMA.S_mo_44865.p n * OMA.S_mo_44865.p n := sq _
    _ = (∏ k ∈ n.divisors, k) * (∏ k ∈ n.divisors, n / k) := by rw [hrev]; rfl
    _ = ∏ k ∈ n.divisors, (k * (n / k)) := (Finset.prod_mul_distrib).symm
    _ = ∏ _k ∈ n.divisors, n := by
      refine Finset.prod_congr rfl fun k hk => ?_
      exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)
    _ = n ^ OMA.S_mo_44865.d n := by rw [Finset.prod_const]; rfl

theorem OMA.solution : OMA.R_mo_44865_R1.H1 := by
  intro n hn hlc m hm hmn
  have hd : OMA.S_mo_44865.d m ≤ OMA.S_mo_44865.d n := hlc m hm hmn
  have hsq : OMA.S_mo_44865.p m ^ 2 ≤ OMA.S_mo_44865.p n ^ 2 := by
    rw [prod_divisors_sq hm, prod_divisors_sq hn]
    calc
      m ^ OMA.S_mo_44865.d m ≤ n ^ OMA.S_mo_44865.d m := Nat.pow_le_pow_left (le_of_lt hmn) _
      _ ≤ n ^ OMA.S_mo_44865.d n := Nat.pow_le_pow_right hn hd
  nlinarith
