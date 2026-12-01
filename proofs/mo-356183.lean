import OMAStatements.S_mo_356183

open OMA.S_mo_356183

theorem OMA.solution : type_of% @OMA.S_mo_356183.main := by
  intro c₁ c₂ u v _hc1 hc12 _hu _hv
  unfold objective
  have heu : 0 < Real.exp u := Real.exp_pos u
  have hev : 0 < Real.exp v := Real.exp_pos v
  have hev1 : 0 < Real.exp (v + 1) := Real.exp_pos (v + 1)
  have hlt : Real.exp v < Real.exp (v + 1) := Real.exp_lt_exp.mpr (by linarith)
  have hd1 : 0 < Real.exp u + Real.exp v := by linarith
  have hd2 : 0 < Real.exp u + Real.exp (v + 1) := by linarith
  rw [div_lt_div_iff₀ hd1 hd2]
  have hpos : 0 < (c₂ - c₁) * Real.exp u * (Real.exp (v + 1) - Real.exp v) :=
    mul_pos (mul_pos (by linarith) heu) (by linarith)
  linarith
