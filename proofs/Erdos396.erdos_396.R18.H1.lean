import OMAReductions.R_Erdos396_erdos_396_R18

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R18.H1 := by
  constructor
  · intro n
    induction n with
    | zero => simp [Nat.centralBinom]
    | succ n ih =>
      have hsucc : (n + 1) * (n + 1).centralBinom = 2 * (2 * n + 1) * n.centralBinom := by
        have h1 := Nat.succ_mul_centralBinom_succ n
        linarith
      calc
        (n + 1).factorial * (n + 1).centralBinom
            = n.factorial * ((n + 1) * (n + 1).centralBinom) := by
                rw [Nat.factorial_succ]; ring
        _ = n.factorial * (2 * (2 * n + 1) * n.centralBinom) := by rw [hsucc]
        _ = 2 * (2 * n + 1) * (n.factorial * n.centralBinom) := by ring
        _ = 2 * (2 * n + 1) * (2 ^ n * ∏ j ∈ Finset.range n, (2 * j + 1)) := by rw [ih]
        _ = 2 ^ (n + 1) * ∏ j ∈ Finset.range (n + 1), (2 * j + 1) := by
              rw [Finset.prod_range_succ, pow_succ]; ring
  · intro B n hB
    have hdvd_succ : n + 1 ∣ n.centralBinom := by
      have hch : (2 * n + 1).choose (n + 1) * (n + 1) = (2 * n + 1) * n.centralBinom := by
        rw [Nat.centralBinom]
        have := Nat.add_one_mul_choose_eq (2 * n) n
        linarith
      have hdvd1 : n + 1 ∣ (2 * n + 1) * n.centralBinom := ⟨(2 * n + 1).choose (n + 1), by linarith⟩
      have hcop : Nat.Coprime (n + 1) (2 * n + 1) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have h1 : Nat.gcd (n + 1) (2 * n + 1) ∣ 2 * (n + 1) :=
          dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
        have h2 : Nat.gcd (n + 1) (2 * n + 1) ∣ 2 * n + 1 := Nat.gcd_dvd_right _ _
        have h3 : Nat.gcd (n + 1) (2 * n + 1) ∣ 2 * (n + 1) - (2 * n + 1) := Nat.dvd_sub h1 h2
        have h4 : 2 * (n + 1) - (2 * n + 1) = 1 := by omega
        rw [h4] at h3
        exact Nat.eq_one_of_dvd_one h3
      exact hcop.dvd_of_dvd_mul_left hdvd1
    exact dvd_trans hB hdvd_succ
