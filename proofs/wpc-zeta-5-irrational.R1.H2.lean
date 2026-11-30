import OMAReductions.R_wpc_zeta_5_irrational_R1

/-! Proof of wpc-zeta-5-irrational.R1.H2.
Every real number transcendental over `ℚ` is irrational (`Transcendental.irrational`). -/

theorem OMA.solution : OMA.R_wpc_zeta_5_irrational_R1.H2 := by
  intro ht
  exact ht.irrational
