import OMAStatements.S_mo_72473

open MeasureTheory Set
open OMA.S_mo_72473

private lemma integrand_integrable {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ) (hf : Integrable f μ) (c a : ℝ) :
    Integrable (fun x => max (f x - a) 0 - c * max (a - f x) 0) μ := by
  have h1 : Integrable (fun x => f x - a) μ := hf.sub (integrable_const a)
  have h2 : Integrable (fun x => a - f x) μ := (integrable_const a).sub hf
  exact (h1.sup (integrable_const 0)).sub ((h2.sup (integrable_const 0)).const_mul c)

private lemma pointwise_bounds (y c a b : ℝ) (hc : 0 < c) (hab : a ≤ b) :
    let g := fun t => max (y - t) 0 - c * max (t - y) 0
    g b - g a ≤ -(min 1 c) * (b - a) ∧ -(max 1 c) * (b - a) ≤ g b - g a := by
  dsimp only
  have hm1 : min 1 c ≤ 1 := min_le_left 1 c
  have hmc : min 1 c ≤ c := min_le_right 1 c
  have hM1 : 1 ≤ max 1 c := le_max_left 1 c
  have hMc : c ≤ max 1 c := le_max_right 1 c
  by_cases h1 : b ≤ y
  · have hya : 0 ≤ y - a := by linarith
    have hyb : 0 ≤ y - b := by linarith
    rw [max_eq_left hyb, max_eq_right (by linarith), max_eq_left hya, max_eq_right (by linarith)]
    constructor <;> nlinarith
  · push_neg at h1
    by_cases h2 : a ≤ y
    · rw [max_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_left (by linarith), max_eq_right (by linarith)]
      constructor <;> nlinarith
    · push_neg at h2
      rw [max_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_right (by linarith), max_eq_left (by linarith)]
      constructor <;> nlinarith

private lemma balance_bounds {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ) (hf : Integrable f μ)
    (c : ℝ) (hc : 0 < c) {a b : ℝ} (hab : a ≤ b) :
    balance μ f c b - balance μ f c a ≤ -(min 1 c) * (b - a) ∧
      -(max 1 c) * (b - a) ≤ balance μ f c b - balance μ f c a := by
  have hint_a := integrand_integrable μ f hf c a
  have hint_b := integrand_integrable μ f hf c b
  have hsub : balance μ f c b - balance μ f c a =
      ∫ x, ((max (f x - b) 0 - c * max (b - f x) 0) -
        (max (f x - a) 0 - c * max (a - f x) 0)) ∂μ := by
    unfold balance
    rw [← integral_sub hint_b hint_a]
  have hconst1 : ∫ _ : X, -(min 1 c) * (b - a) ∂μ = -(min 1 c) * (b - a) := by
    simp [integral_const]
  have hconst2 : ∫ _ : X, -(max 1 c) * (b - a) ∂μ = -(max 1 c) * (b - a) := by
    simp [integral_const]
  rw [hsub]
  constructor
  · rw [← hconst1]
    exact integral_mono (hint_b.sub hint_a) (integrable_const _)
      (fun x => (pointwise_bounds (f x) c a b hc hab).1)
  · rw [← hconst2]
    exact integral_mono (integrable_const _) (hint_b.sub hint_a)
      (fun x => (pointwise_bounds (f x) c a b hc hab).2)

private lemma weight_measurable {X : Type} [MeasurableSpace X] (c : ℝ) {s : Set X}
    (hs : MeasurableSet s) : Measurable (weight c s) := by
  unfold weight
  exact measurable_const.ite hs measurable_const

private lemma weight_integrable {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (c : ℝ) {s : Set X} (hs : MeasurableSet s) :
    Integrable (weight c s) μ := by
  refine Integrable.mono' (integrable_const (max |c| 1))
    (weight_measurable c hs).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  unfold weight
  split_ifs
  · exact le_max_left _ _
  · simpa using le_max_right |c| 1

private lemma weight_mul_integrable {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ) (hf : Integrable f μ)
    (c : ℝ) {s : Set X} (hs : MeasurableSet s) :
    Integrable (fun x => weight c s x * f x) μ := by
  refine Integrable.mono' (hf.norm.const_mul (max |c| 1))
    ((weight_measurable c hs).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hw : |weight c s x| ≤ max |c| 1 := by
    unfold weight
    split_ifs
    · exact le_max_left _ _
    · simpa using le_max_right |c| 1
  exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)

private lemma integral_weight_pos {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (c : ℝ) (hc : 0 < c) {s : Set X}
    (hs : MeasurableSet s) :
    0 < ∫ x, weight c s x ∂μ := by
  have hm_pos : 0 < min c 1 := lt_min hc zero_lt_one
  have hle : ∫ _ : X, min c 1 ∂μ ≤ ∫ x, weight c s x ∂μ := by
    apply integral_mono (integrable_const _) (weight_integrable μ c hs)
    intro x
    unfold weight
    split_ifs
    · exact min_le_left c 1
    · exact min_le_right c 1
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hle
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_72473.main := by
  intro X _ μ _ f c hfm hfi hc
  have hmin_pos : 0 < min 1 c := lt_min zero_lt_one hc
  have hmax_pos : 0 < max 1 c := lt_max_of_lt_left zero_lt_one
  have hstrict : StrictAnti (balance μ f c) := by
    intro a b hab
    have h := (balance_bounds μ f hfi c hc hab.le).1
    nlinarith
  have hcont : Continuous (balance μ f c) := by
    rw [Metric.continuous_iff]
    intro a ε hε
    refine ⟨ε / max 1 c, div_pos hε hmax_pos, fun b hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rcases le_total a b with hab | hba
    · have hb := balance_bounds μ f hfi c hc hab
      have hsub : b - a < ε / max 1 c := by
        rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hdist
      have hmul : max 1 c * (b - a) < ε := (lt_div_iff₀' hmax_pos).mp hsub
      rw [abs_lt]
      constructor <;> nlinarith
    · have hb := balance_bounds μ f hfi c hc hba
      have hsub : a - b < ε / max 1 c := by
        have : |b - a| = a - b := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba)]
        linarith
      have hmul : max 1 c * (a - b) < ε := (lt_div_iff₀' hmax_pos).mp hsub
      rw [abs_lt]
      constructor <;> nlinarith
  have hex_uniq : ∃! a, balance μ f c a = 0 := by
    let v0 := balance μ f c 0
    let R : ℝ := |v0| / min 1 c + 1
    have hR_pos : 0 < R := by positivity
    have hpos : 0 ≤ balance μ f c (-R) := by
      have hb := (balance_bounds μ f hfi c hc (show -R ≤ 0 by linarith)).1
      have hmul : min 1 c * R = |v0| + min 1 c := by
        dsimp [R]; field_simp [hmin_pos.ne']
      have hge : v0 ≥ -|v0| := neg_abs_le v0
      nlinarith
    have hneg : balance μ f c R ≤ 0 := by
      have hb := (balance_bounds μ f hfi c hc (show (0 : ℝ) ≤ R by linarith)).1
      have hmul : min 1 c * R = |v0| + min 1 c := by
        dsimp [R]; field_simp [hmin_pos.ne']
      have hle : v0 ≤ |v0| := le_abs_self v0
      nlinarith
    have hmem : (0 : ℝ) ∈ Set.Icc (balance μ f c R) (balance μ f c (-R)) := ⟨hneg, hpos⟩
    obtain ⟨a, _, ha⟩ := intermediate_value_Icc' (show -R ≤ R by linarith) hcont.continuousOn hmem
    refine ⟨a, ha, fun b hb => ?_⟩
    rcases lt_trichotomy b a with hlt | rfl | hgt
    · exact absurd (hstrict hlt) (by linarith)
    · rfl
    · exact absurd (hstrict hgt) (by linarith)
  refine ⟨hex_uniq, fun a ha => ?_⟩
  have hmem_a : a ∈ weightedMean μ f c '' {s | MeasurableSet s} := by
    let s0 : Set X := {x | f x ≤ a}
    have hs0 : MeasurableSet s0 := hfm measurableSet_Iic
    refine ⟨s0, hs0, ?_⟩
    unfold weightedMean
    have hden_pos := integral_weight_pos μ c hc hs0
    rw [div_eq_iff hden_pos.ne']
    have hdiff : (∫ x, weight c s0 x * f x ∂μ) - a * (∫ x, weight c s0 x ∂μ) = 0 := by
      rw [← integral_const_mul,
        ← integral_sub (weight_mul_integrable μ f hfi c hs0) ((weight_integrable μ c hs0).const_mul a)]
      have hpt : (fun x => weight c s0 x * f x - a * weight c s0 x) =
          (fun x => max (f x - a) 0 - c * max (a - f x) 0) := by
        ext x
        unfold weight s0
        by_cases hfx : f x ≤ a
        · simp only [Set.mem_setOf_eq, hfx, ↓reduceIte]
          rw [max_eq_right (by linarith), max_eq_left (by linarith)]
          ring
        · push_neg at hfx
          simp only [Set.mem_setOf_eq, not_le.mpr hfx, ↓reduceIte]
          rw [max_eq_left (by linarith), max_eq_right (by linarith)]
          ring
      rw [hpt]
      exact ha
    linarith
  constructor
  · intro hc1
    refine ⟨hmem_a, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    unfold weightedMean
    have hden_pos := integral_weight_pos μ c hc hs
    rw [le_div_iff₀ hden_pos]
    have hge : 0 ≤ (∫ x, weight c s x * f x ∂μ) - a * (∫ x, weight c s x ∂μ) := by
      rw [← integral_const_mul,
        ← integral_sub (weight_mul_integrable μ f hfi c hs) ((weight_integrable μ c hs).const_mul a)]
      rw [← ha]
      apply integral_mono (integrand_integrable μ f hfi c a)
        ((weight_mul_integrable μ f hfi c hs).sub ((weight_integrable μ c hs).const_mul a))
      intro x
      dsimp only [Pi.sub_apply]
      unfold weight
      by_cases hfx : f x ≤ a
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        split_ifs <;> nlinarith
      · push_neg at hfx
        rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        split_ifs <;> nlinarith
    linarith
  · intro hc1
    refine ⟨hmem_a, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    unfold weightedMean
    have hden_pos := integral_weight_pos μ c hc hs
    rw [div_le_iff₀ hden_pos]
    have hle : (∫ x, weight c s x * f x ∂μ) - a * (∫ x, weight c s x ∂μ) ≤ 0 := by
      rw [← integral_const_mul,
        ← integral_sub (weight_mul_integrable μ f hfi c hs) ((weight_integrable μ c hs).const_mul a)]
      rw [← ha]
      apply integral_mono
        ((weight_mul_integrable μ f hfi c hs).sub ((weight_integrable μ c hs).const_mul a))
        (integrand_integrable μ f hfi c a)
      intro x
      dsimp only [Pi.sub_apply]
      unfold weight
      by_cases hfx : f x ≤ a
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        split_ifs <;> nlinarith
      · push_neg at hfx
        rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        split_ifs <;> nlinarith
    linarith
