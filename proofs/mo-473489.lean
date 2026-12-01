import OMAStatements.S_mo_473489

open Filter MeasureTheory
open scoped ENNReal Topology

private noncomputable def seqX (k : ℕ) : ℝ := (2 : ℝ) ^ (4 ^ k)

private lemma seqX_pos (k : ℕ) : 0 < seqX k := by
  dsimp only [seqX]; positivity

private lemma seqX_strictMono : StrictMono seqX := by
  intro a b hab
  dsimp only [seqX]
  have h4 : 4 ^ a < 4 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
  exact pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) h4

private lemma two_mul_seqX_le (k : ℕ) : 2 * seqX k ≤ seqX (k + 1) := by
  dsimp only [seqX]
  have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
  have hle : 4 ^ k + 1 ≤ 4 ^ (k + 1) := by
    rw [pow_succ]
    omega
  calc (2 : ℝ) * (2 : ℝ) ^ (4 ^ k) = (2 : ℝ) ^ (4 ^ k + 1) := by rw [pow_succ, mul_comm]
    _ ≤ (2 : ℝ) ^ (4 ^ (k + 1)) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle

private lemma exists_lt_seqX (t : ℝ) : ∃ k : ℕ, t < seqX k := by
  obtain ⟨m, hm⟩ := exists_nat_gt t
  refine ⟨m, lt_of_lt_of_le hm ?_⟩
  dsimp only [seqX]
  have h1 : m ≤ 4 ^ m := by
    calc m ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_two_pow_self)
      _ ≤ 4 ^ m := Nat.pow_le_pow_left (by norm_num) m
  have h2 : m ≤ 2 ^ (4 ^ m) := le_trans h1 (Nat.le_of_lt Nat.lt_two_pow_self)
  exact_mod_cast h2

private noncomputable def idxX (t : ℝ) : ℕ := by
  classical
  exact Nat.find (exists_lt_seqX t)

private noncomputable def stepF (t : ℝ) : ℝ := 1 / seqX (idxX t)

private lemma stepF_pos (t : ℝ) : 0 < stepF t := by
  dsimp only [stepF]
  exact one_div_pos.mpr (seqX_pos _)

private lemma stepF_antitone : Antitone stepF := by
  intro s t hst
  dsimp only [stepF]
  apply one_div_le_one_div_of_le (seqX_pos _)
  apply seqX_strictMono.monotone
  classical
  have ht : t < seqX (idxX t) := Nat.find_spec (exists_lt_seqX t)
  exact Nat.find_min' (exists_lt_seqX s) (lt_of_le_of_lt hst ht)

private lemma idxX_eq_succ {k : ℕ} {t : ℝ} (hlo : seqX k ≤ t) (hhi : t < seqX (k + 1)) :
    idxX t = k + 1 := by
  classical
  dsimp only [idxX]
  apply le_antisymm
  · exact Nat.find_min' (exists_lt_seqX t) hhi
  · rw [Nat.le_find_iff]
    intro j hj
    have hjk : j ≤ k := by omega
    have hxj : seqX j ≤ seqX k := seqX_strictMono.monotone hjk
    linarith

private lemma stepF_on_Ico {k : ℕ} {t : ℝ} (ht : t ∈ Set.Ico (seqX k) (seqX (k + 1))) :
    stepF t = 1 / seqX (k + 1) := by
  dsimp only [stepF]
  rw [idxX_eq_succ ht.1 ht.2]

private lemma lintegral_stepF_eq_top :
    (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (stepF t)) = ⊤ := by
  have hge : ∀ N : ℕ, (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ≤
      ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (stepF t) := by
    intro N
    let I : ℕ → Set ℝ := fun k => Set.Ico (seqX k) (seqX (k + 1))
    have hsub : (⋃ k ∈ Finset.range N, I k) ⊆ Set.Ici (0 : ℝ) := by
      intro t ht
      simp only [Set.mem_iUnion, Finset.mem_range] at ht
      obtain ⟨k, _, hk⟩ := ht
      exact le_trans (seqX_pos k).le hk.1
    have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) I := by
      intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_left]
      intro t ha hb
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have : seqX (a + 1) ≤ seqX b := seqX_strictMono.monotone (by omega)
        linarith [ha.2, hb.1]
      · have : seqX (b + 1) ≤ seqX a := seqX_strictMono.monotone (by omega)
        linarith [hb.2, ha.1]
    have hmeas : ∀ k ∈ Finset.range N, MeasurableSet (I k) := fun k _ => measurableSet_Ico
    have hsum :
        (∑ k ∈ Finset.range N, ∫⁻ t in I k, ENNReal.ofReal (stepF t)) =
          ∫⁻ t in ⋃ k ∈ Finset.range N, I k, ENNReal.ofReal (stepF t) :=
      (lintegral_biUnion_finset hdisj hmeas _).symm
    have hterm : ∀ k ∈ Finset.range N,
        ENNReal.ofReal (1 / 2) ≤ ∫⁻ t in I k, ENNReal.ofReal (stepF t) := by
      intro k _
      have heq : ∫⁻ t in I k, ENNReal.ofReal (stepF t) =
          ∫⁻ _ in I k, ENNReal.ofReal (1 / seqX (k + 1)) := by
        apply setLIntegral_congr_fun measurableSet_Ico
        intro t ht
        dsimp only
        rw [stepF_on_Ico ht]
      rw [heq, setLIntegral_const, Real.volume_Ico]
      rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr (seqX_pos (k + 1)).le)]
      apply ENNReal.ofReal_le_ofReal
      have hpos := seqX_pos (k + 1)
      have h2 := two_mul_seqX_le k
      rw [one_div_mul_eq_div, le_div_iff₀ hpos]
      linarith
    calc (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2)
        = ∑ _k ∈ Finset.range N, ENNReal.ofReal (1 / 2) := by simp
      _ ≤ ∑ k ∈ Finset.range N, ∫⁻ t in I k, ENNReal.ofReal (stepF t) :=
          Finset.sum_le_sum hterm
      _ = ∫⁻ t in ⋃ k ∈ Finset.range N, I k, ENNReal.ofReal (stepF t) := hsum
      _ ≤ ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (stepF t) :=
          lintegral_mono_set hsub
  by_contra hne
  have hlt : (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (stepF t)) < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (stepF t)).toReal)
  have hbound := hge N
  have htoReal : ((N : ℝ≥0∞) * ENNReal.ofReal (1 / 2)).toReal ≤
      (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (stepF t)).toReal :=
    ENNReal.toReal_mono hne hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by norm_num)] at htoReal
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_473489.main := by
  classical
  intro hall
  obtain ⟨h, hh_pos, _, _, hh_le, _, hh_rv⟩ :=
    hall stepF (fun t _ => stepF_pos t) (stepF_antitone.antitoneOn _) lintegral_stepF_eq_top
  have h2 := hh_rv 2 (by norm_num)
  rw [Metric.tendsto_atTop] at h2
  obtain ⟨T₁, hT₁⟩ := h2 (1 / 4) (by norm_num)
  let T₀ : ℝ := max T₁ 1
  have hT₀_ge1 : 1 ≤ T₀ := le_max_right _ _
  have hT₀_geT1 : T₁ ≤ T₀ := le_max_left _ _
  have hT₀_pos : 0 < T₀ := by linarith
  have hstep : ∀ t ≥ T₀, (1 / 4 : ℝ) * h t ≤ h (2 * t) := by
    intro t ht
    have hd := hT₁ t (le_trans hT₀_geT1 ht)
    rw [Real.dist_eq] at hd
    have hht : 0 < h t := hh_pos t (by linarith)
    have hrat : (1 / 4 : ℝ) ≤ h (2 * t) / h t := by
      have habs := abs_lt.mp hd
      linarith
    exact (le_div_iff₀ hht).mp hrat
  have hiter : ∀ n : ℕ, (1 / 4 : ℝ) ^ n * h T₀ ≤ h ((2 : ℝ) ^ n * T₀) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hge : T₀ ≤ (2 : ℝ) ^ n * T₀ := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        nlinarith
      have hs := hstep ((2 : ℝ) ^ n * T₀) hge
      calc (1 / 4 : ℝ) ^ (n + 1) * h T₀
          = (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ n * h T₀) := by rw [pow_succ']; ring
        _ ≤ (1 / 4 : ℝ) * h ((2 : ℝ) ^ n * T₀) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ h (2 * ((2 : ℝ) ^ n * T₀)) := hs
        _ = h ((2 : ℝ) ^ (n + 1) * T₀) := by rw [pow_succ', mul_assoc]
  have hh0_pos : 0 < h T₀ := hh_pos T₀ (by linarith)
  obtain ⟨k₁, hk₁⟩ := exists_lt_seqX T₀
  obtain ⟨k₂, hk₂⟩ := exists_lt_seqX (1 / h T₀)
  let k : ℕ := max k₁ k₂
  have hT₀_le : T₀ ≤ seqX k :=
    le_trans hk₁.le (seqX_strictMono.monotone (le_max_left _ _))
  have hinv_lt : 1 / h T₀ < seqX k :=
    lt_of_lt_of_le hk₂ (seqX_strictMono.monotone (le_max_right _ _))
  have hex_n : ∃ m : ℕ, seqX k ≤ (2 : ℝ) ^ m * T₀ := by
    refine ⟨4 ^ k, ?_⟩
    dsimp only [seqX]
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (4 ^ k) by positivity]
  let n : ℕ := Nat.find hex_n
  have hn_ge : seqX k ≤ (2 : ℝ) ^ n * T₀ := Nat.find_spec hex_n
  have hn_le : n ≤ 4 ^ k := Nat.find_min' hex_n (by
    dsimp only [seqX]
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (4 ^ k) by positivity])
  have hn_lt_next : (2 : ℝ) ^ n * T₀ < seqX (k + 1) := by
    cases hn0 : n with
    | zero =>
      simp only [pow_zero, one_mul]
      exact lt_of_le_of_lt hT₀_le (seqX_strictMono (Nat.lt_succ_self k))
    | succ m =>
      have hm_lt : (2 : ℝ) ^ m * T₀ < seqX k := by
        by_contra hnot
        push Not at hnot
        have hle := Nat.find_min' hex_n hnot
        omega
      calc (2 : ℝ) ^ (m + 1) * T₀ = 2 * ((2 : ℝ) ^ m * T₀) := by rw [pow_succ']; ring
        _ < 2 * seqX k := by linarith
        _ ≤ seqX (k + 1) := two_mul_seqX_le k
  have hupper : h ((2 : ℝ) ^ n * T₀) ≤ 1 / seqX (k + 1) := by
    calc h ((2 : ℝ) ^ n * T₀) ≤ stepF ((2 : ℝ) ^ n * T₀) := hh_le _ (by positivity)
      _ = 1 / seqX (k + 1) := stepF_on_Ico ⟨hn_ge, hn_lt_next⟩
  have hlower : (1 / 4 : ℝ) ^ (4 ^ k) * h T₀ ≤ h ((2 : ℝ) ^ n * T₀) := by
    have hpow : (1 / 4 : ℝ) ^ (4 ^ k) ≤ (1 / 4 : ℝ) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn_le
    exact le_trans (mul_le_mul_of_nonneg_right hpow hh0_pos.le) (hiter n)
  have hcomb : (1 / 4 : ℝ) ^ (4 ^ k) * h T₀ ≤ 1 / seqX (k + 1) := le_trans hlower hupper
  have hseq4 : seqX (k + 1) = (seqX k) ^ 4 := by
    dsimp only [seqX]
    rw [pow_succ, pow_mul]
  have h4pow : (1 / 4 : ℝ) ^ (4 ^ k) = 1 / (seqX k) ^ 2 := by
    dsimp only [seqX]
    rw [one_div_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 (4 ^ k), pow_mul]
  rw [hseq4, h4pow] at hcomb
  have hxk_pos : 0 < seqX k := seqX_pos k
  have hcontra : h T₀ * (seqX k) ^ 2 ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hcomb (by positivity : (0 : ℝ) ≤ (seqX k) ^ 4)
    have hlhs : 1 / (seqX k) ^ 2 * h T₀ * (seqX k) ^ 4 = h T₀ * (seqX k) ^ 2 := by
      field_simp [hxk_pos.ne']
    have hrhs : 1 / (seqX k) ^ 4 * (seqX k) ^ 4 = 1 := by
      field_simp [hxk_pos.ne']
    linarith
  have h1lt : 1 < seqX k * h T₀ := (div_lt_iff₀ hh0_pos).mp hinv_lt
  have hxk_ge1 : 1 ≤ seqX k := by
    dsimp only [seqX]
    exact one_le_pow₀ (by norm_num)
  nlinarith
