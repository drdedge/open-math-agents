import OMAReductions.R_Erdos396_erdos_396_R25

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R25.H1 := by
  have h1 : ∀ n m : ℕ, m ≤ n → n.descFactorial m * (n - m).factorial = n.factorial := by
    intro n m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hle : m ≤ n := by omega
      have hsub : n - m = (n - (m + 1)) + 1 := by omega
      calc
        n.descFactorial (m + 1) * (n - (m + 1)).factorial
            = (n - m) * n.descFactorial m * (n - (m + 1)).factorial := by
                rw [Nat.descFactorial_succ]
        _ = n.descFactorial m * ((n - m) * (n - (m + 1)).factorial) := by ring
        _ = n.descFactorial m * (n - m).factorial := by
              conv_rhs => rw [hsub, Nat.factorial_succ]
              rw [hsub]
        _ = n.factorial := ih hle
  have h2 : ∀ n : ℕ, n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    intro n
    rw [Nat.centralBinom]
    have hch := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at hch
    exact hch
  refine ⟨h1, h2, fun k n hkn => ?_⟩
  have hpos_m : 0 < (n - (k + 1)).factorial * (n.factorial * n.factorial) := by positivity
  have hlhs :
      n.descFactorial (k + 1) * ((n - (k + 1)).factorial * (n.factorial * n.factorial)) =
        (n.factorial) ^ 3 := by
    calc
      n.descFactorial (k + 1) * ((n - (k + 1)).factorial * (n.factorial * n.factorial))
          = (n.descFactorial (k + 1) * (n - (k + 1)).factorial) * (n.factorial * n.factorial) := by ring
      _ = n.factorial * (n.factorial * n.factorial) := by rw [h1 n (k + 1) (by omega)]
      _ = (n.factorial) ^ 3 := by ring
  have hrhs :
      n.centralBinom * ((n - (k + 1)).factorial * (n.factorial * n.factorial)) =
        (2 * n).factorial * (n - (k + 1)).factorial := by
    calc
      n.centralBinom * ((n - (k + 1)).factorial * (n.factorial * n.factorial))
          = (n.centralBinom * n.factorial * n.factorial) * (n - (k + 1)).factorial := by ring
      _ = (2 * n).factorial * (n - (k + 1)).factorial := by rw [h2 n]
  constructor
  · rw [← Nat.mul_dvd_mul_iff_right hpos_m, hlhs, hrhs]
  · intro p
    have hdf_nz : n.descFactorial (k + 1) ≠ 0 := by
      intro h0
      have := h1 n (k + 1) (by omega)
      rw [h0, zero_mul] at this
      exact Nat.factorial_ne_zero n this.symm
    have hcb_nz : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
    have hm_nz : (n - (k + 1)).factorial * (n.factorial * n.factorial) ≠ 0 := hpos_m.ne'
    have hfl := congrArg (fun x => x.factorization p) hlhs
    have hfr := congrArg (fun x => x.factorization p) hrhs
    rw [Nat.factorization_mul hdf_nz hm_nz, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfl
    rw [Nat.factorization_mul hcb_nz hm_nz, Finsupp.add_apply,
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), Finsupp.add_apply] at hfr
    omega
