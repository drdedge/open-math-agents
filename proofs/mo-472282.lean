import OMAStatements.S_mo_472282

open OMA.S_mo_472282
open scoped ContDiff Manifold

private noncomputable def toModelFun (n : ℕ) (M : ↥(momentMatrices (n + 1))) : Model n :=
  WithLp.toLp 2 fun j : Fin (2 * n + 1) =>
    if h : j.val < n then
      Real.log (M.1 0 ⟨j.val, by omega⟩ / M.1 0 ⟨n, by omega⟩)
    else
      M.1 1 ⟨j.val - n, by omega⟩ / M.1 0 ⟨j.val - n, by omega⟩

private noncomputable def weightW (n : ℕ) (v : Model n) (i : Fin (n + 1)) : ℝ :=
  if h : i.val < n then v.ofLp ⟨i.val, by omega⟩ else 0

private noncomputable def weightZ (n : ℕ) (v : Model n) : ℝ :=
  ∑ j : Fin (n + 1), Real.exp (weightW n v j)

private lemma weightZ_pos (n : ℕ) (v : Model n) : 0 < weightZ n v :=
  Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty

private noncomputable def fromModelMat (n : ℕ) (v : Model n) : ℕ → Fin (n + 1) → ℝ :=
  fun k i => (Real.exp (weightW n v i) / weightZ n v) * (v.ofLp ⟨n + i.val, by omega⟩) ^ k

private lemma fromModelMat_mem (n : ℕ) (v : Model n) :
    fromModelMat n v ∈ momentMatrices (n + 1) := by
  refine ⟨fun i => Real.exp (weightW n v i) / weightZ n v,
    fun i => v.ofLp ⟨n + i.val, by omega⟩, ?_, ?_, fun _ _ => rfl⟩
  · rw [← Finset.sum_div]
    exact div_self (weightZ_pos n v).ne'
  · intro i
    exact div_pos (Real.exp_pos _) (weightZ_pos n v)

private noncomputable def fromModelFun (n : ℕ) (v : Model n) : ↥(momentMatrices (n + 1)) :=
  ⟨fromModelMat n v, fromModelMat_mem n v⟩

private lemma moment_row0_pos {r : ℕ} (M : ↥(momentMatrices r)) (i : Fin r) :
    0 < M.1 0 i := by
  obtain ⟨c, x, _, hpos, hM⟩ := M.2
  simpa [hM 0 i] using hpos i

private lemma left_inv_model (n : ℕ) (M : ↥(momentMatrices (n + 1))) :
    fromModelFun n (toModelFun n M) = M := by
  obtain ⟨c, x, hsum, hpos, hM⟩ := M.2
  have hrow0 : ∀ i : Fin (n + 1), M.1 0 i = c i := fun i => by simpa using hM 0 i
  have hrow1 : ∀ i : Fin (n + 1), M.1 1 i = c i * x i := fun i => by simpa using hM 1 i
  have hexp_w : ∀ i : Fin (n + 1), Real.exp (weightW n (toModelFun n M) i) = c i / c ⟨n, by omega⟩ := by
    intro i
    dsimp only [weightW, toModelFun]
    by_cases hi : i.val < n
    · rw [dif_pos hi, dif_pos hi]
      have hidx : (⟨i.val, by omega⟩ : Fin (n + 1)) = i := Fin.ext rfl
      rw [hidx, hrow0 i, hrow0 ⟨n, by omega⟩]
      exact Real.exp_log (div_pos (hpos i) (hpos ⟨n, by omega⟩))
    · rw [dif_neg hi, Real.exp_zero]
      have hi_lt : i.val < n + 1 := i.isLt
      have hi_eq : i = ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hi_eq, div_self (hpos ⟨n, by omega⟩).ne']
  have hZ : weightZ n (toModelFun n M) = 1 / c ⟨n, by omega⟩ := by
    unfold weightZ
    simp_rw [hexp_w]
    rw [← Finset.sum_div, hsum]
  apply Subtype.ext
  funext k i
  dsimp only [fromModelFun, fromModelMat]
  rw [hexp_w i, hZ]
  have hc_eq : (c i / c ⟨n, by omega⟩) / (1 / c ⟨n, by omega⟩) = c i := by
    have hcn : c ⟨n, by omega⟩ ≠ 0 := (hpos ⟨n, by omega⟩).ne'
    field_simp [hcn]
  have hx_eq : (toModelFun n M).ofLp ⟨n + i.val, by omega⟩ = x i := by
    dsimp only [toModelFun]
    have hnot : ¬ (n + i.val < n) := by omega
    rw [dif_neg hnot]
    have hsub : (⟨n + i.val - n, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by simp)
    rw [hsub, hrow1 i, hrow0 i, mul_div_cancel_left₀ _ (hpos i).ne']
  rw [hc_eq, hx_eq, hM k i]

private lemma right_inv_model (n : ℕ) (v : Model n) :
    toModelFun n (fromModelFun n v) = v := by
  ext j
  dsimp only [toModelFun, fromModelFun, fromModelMat]
  by_cases hj : j.val < n
  · rw [dif_pos hj]
    have hZne : weightZ n v ≠ 0 := (weightZ_pos n v).ne'
    have hwn : weightW n v ⟨n, by omega⟩ = 0 := by simp [weightW]
    have hwj : weightW n v ⟨j.val, by omega⟩ = v.ofLp j := by
      dsimp only [weightW]
      rw [dif_pos hj]
    simp only [pow_zero, mul_one, hwn, Real.exp_zero, hwj]
    rw [div_div_div_cancel_right₀ hZne, div_one, Real.log_exp]
  · rw [dif_neg hj]
    have hpos : Real.exp (weightW n v ⟨j.val - n, by omega⟩) / weightZ n v ≠ 0 :=
      (div_pos (Real.exp_pos _) (weightZ_pos n v)).ne'
    simp only [pow_one, pow_zero, mul_one]
    rw [mul_div_cancel_left₀ _ hpos]
    exact congrArg v.ofLp (Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hj)))

private lemma continuous_toModelFun (n : ℕ) : Continuous (toModelFun n) := by
  unfold toModelFun
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (2 * n + 1) => ℝ)).comp ?_
  refine continuous_pi fun j => ?_
  by_cases hj : j.val < n
  · simp only [dif_pos hj]
    have hnum : Continuous fun M : ↥(momentMatrices (n + 1)) => M.1 0 ⟨j.val, by omega⟩ :=
      (continuous_apply _).comp ((continuous_apply 0).comp continuous_subtype_val)
    have hden : Continuous fun M : ↥(momentMatrices (n + 1)) => M.1 0 ⟨n, by omega⟩ :=
      (continuous_apply _).comp ((continuous_apply 0).comp continuous_subtype_val)
    refine Continuous.log (hnum.div hden (fun M => (moment_row0_pos M _).ne')) ?_
    intro M
    exact (div_pos (moment_row0_pos M _) (moment_row0_pos M _)).ne'
  · simp only [dif_neg hj]
    have hnum : Continuous fun M : ↥(momentMatrices (n + 1)) => M.1 1 ⟨j.val - n, by omega⟩ :=
      (continuous_apply _).comp ((continuous_apply 1).comp continuous_subtype_val)
    have hden : Continuous fun M : ↥(momentMatrices (n + 1)) => M.1 0 ⟨j.val - n, by omega⟩ :=
      (continuous_apply _).comp ((continuous_apply 0).comp continuous_subtype_val)
    exact hnum.div hden (fun M => (moment_row0_pos M _).ne')

private lemma continuous_fromModelFun (n : ℕ) : Continuous (fromModelFun n) := by
  refine Continuous.subtype_mk ?_ _
  have hof : Continuous (fun v : Model n => v.ofLp) := PiLp.continuous_ofLp 2 _
  have hw : ∀ i : Fin (n + 1), Continuous (fun v : Model n => weightW n v i) := by
    intro i
    unfold weightW
    by_cases hi : i.val < n
    · simp only [dif_pos hi]
      exact (continuous_apply _).comp hof
    · simp only [dif_neg hi]
      exact continuous_const
  have hZ : Continuous (weightZ n) :=
    continuous_finset_sum _ fun j _ => Real.continuous_exp.comp (hw j)
  refine continuous_pi fun k => continuous_pi fun i => ?_
  have hc : Continuous fun v : Model n => Real.exp (weightW n v i) / weightZ n v :=
    (Real.continuous_exp.comp (hw i)).div hZ (fun v => (weightZ_pos n v).ne')
  have hx : Continuous fun v : Model n => (v.ofLp ⟨n + i.val, by omega⟩) ^ k :=
    ((continuous_apply _).comp hof).pow k
  exact hc.mul hx

private noncomputable def momentHomeomorph (n : ℕ) : ↥(momentMatrices (n + 1)) ≃ₜ Model n where
  toFun := toModelFun n
  invFun := fromModelFun n
  left_inv := left_inv_model n
  right_inv := right_inv_model n
  continuous_toFun := continuous_toModelFun n
  continuous_invFun := continuous_fromModelFun n

theorem OMA.solution : type_of% @OMA.S_mo_472282.main := by
  intro n
  let e := momentHomeomorph n
  let c : ChartedSpace (Model n) ↥(momentMatrices (n + 1)) :=
    { atlas := {e.toOpenPartialHomeomorph}
      chartAt := fun _ => e.toOpenPartialHomeomorph
      mem_chart_source := fun _ => Set.mem_univ _
      chart_mem_atlas := fun _ => Set.mem_singleton _ }
  refine ⟨c, ?_⟩
  letI := c
  haveI : HasGroupoid ↥(momentMatrices (n + 1))
      (contDiffGroupoid ∞ (modelWithCornersSelf ℝ (Model n))) :=
    ⟨by
      intro f g hf hg
      have hfe : f = e.toOpenPartialHomeomorph := Set.mem_singleton_iff.mp hf
      have hge : g = e.toOpenPartialHomeomorph := Set.mem_singleton_iff.mp hg
      subst hfe; subst hge
      exact StructureGroupoid.mem_of_eqOnSource _ (StructureGroupoid.id_mem _)
        (OpenPartialHomeomorph.symm_trans_self _)⟩
  exact IsManifold.mk' (modelWithCornersSelf ℝ (Model n)) ∞ ↥(momentMatrices (n + 1))
