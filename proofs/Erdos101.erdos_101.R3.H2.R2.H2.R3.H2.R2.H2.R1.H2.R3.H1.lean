import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R3
import Mathlib

/-!
# Balanced Rank-Bucket Slab Partition (`Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R1.H2.R3.H1`)

Selects an injective planar linear projection `p ↦ p 0 + a * p 1` on `T` and groups the strict
projection ranks into buckets of width `T.card / (32 * s) + 1`.
-/

open EuclideanGeometry Finset
open scoped BigOperators

private lemma exists_proj_inj (T : Finset ℝ²) :
    ∃ a : ℝ, ∀ p ∈ T, ∀ q ∈ T, p 0 + a * p 1 = q 0 + a * q 1 → p = q := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
    ((T ×ˢ T).image (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1)))
  refine ⟨a, fun p hp q hq he => ?_⟩
  by_cases h : p 1 = q 1
  · ext i
    fin_cases i
    · change p.ofLp 0 = q.ofLp 0
      rw [h] at he
      linarith
    · exact h
  · have ha' : a = (q 0 - p 0) / (p 1 - q 1) :=
      (eq_div_iff (sub_ne_zero.mpr h)).mpr (by nlinarith [he])
    exact (ha (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ha'.symm⟩)).elim

private lemma rk_lt_card {T : Finset ℝ²} (g : ℝ² → ℝ) {p : ℝ²} (hp : p ∈ T) :
    (T.filter (fun r => g r < g p)).card < T.card := by
  classical
  exact Finset.card_lt_card ⟨Finset.filter_subset _ _,
    fun hsub => (lt_irrefl (g p)) (Finset.mem_filter.mp (hsub hp)).2⟩

private lemma rk_strict_mono {T : Finset ℝ²} (g : ℝ² → ℝ) {p q : ℝ²}
    (hp : p ∈ T) (hlt : g p < g q) :
    (T.filter (fun r => g r < g p)).card < (T.filter (fun r => g r < g q)).card := by
  classical
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro r hr
    obtain ⟨hrT, hrg⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hrT, lt_trans hrg hlt⟩
  · intro hsub
    have hp_in : p ∈ T.filter (fun r => g r < g q) := Finset.mem_filter.mpr ⟨hp, hlt⟩
    exact (lt_irrefl (g p)) (Finset.mem_filter.mp (hsub hp_in)).2

private lemma lt_of_rk_lt {T : Finset ℝ²} (g : ℝ² → ℝ) {p q : ℝ²}
    (hlt : (T.filter (fun r => g r < g p)).card < (T.filter (fun r => g r < g q)).card) :
    g p < g q := by
  classical
  by_contra! hle
  have hsub : T.filter (fun r => g r < g q) ⊆ T.filter (fun r => g r < g p) := by
    intro r hr
    obtain ⟨hrT, hrg⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hrT, lt_of_lt_of_le hrg hle⟩
  exact absurd (Finset.card_le_card hsub) (by omega)

private lemma rk_injOn {T : Finset ℝ²} {g : ℝ² → ℝ}
    (hinj : ∀ p ∈ T, ∀ q ∈ T, g p = g q → p = q) :
    Set.InjOn (fun p => (T.filter (fun r => g r < g p)).card) (T : Set ℝ²) := by
  classical
  intro p hp q hq heq
  dsimp only at heq
  by_contra hpq
  have hne : g p ≠ g q := fun hg => hpq (hinj p hp q hq hg)
  rcases lt_trichotomy (g p) (g q) with hlt | hEq | hgt
  · exact absurd (rk_strict_mono g hp hlt) (by omega)
  · exact hne hEq
  · exact absurd (rk_strict_mono g hq hgt) (by omega)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R3.H1 := by
  classical
  intro s hs
  refine ⟨32 * s, fun T hNT => ?_⟩
  obtain ⟨a, hainj⟩ := exists_proj_inj T
  let g : ℝ² → ℝ := fun p => p 0 + a * p 1
  let rk : ℝ² → ℕ := fun p => (T.filter (fun r => g r < g p)).card
  let M : ℕ := 32 * s
  let B : ℕ := T.card / M + 1
  let f : ℝ² → ℕ := fun p => rk p / B
  have hM_pos : 0 < M := by dsimp [M]; omega
  have hB_pos : 0 < B := Nat.succ_pos _
  refine ⟨a, f, ?_, ?_, ?_⟩
  · intro p hp
    have hrk : rk p < T.card := rk_lt_card g hp
    have hTB : T.card < M * B := by
      have hdm := Nat.div_add_mod T.card M
      have hmod := Nat.mod_lt T.card hM_pos
      have hMB_eq : M * B = M * (T.card / M) + M := by dsimp [B]; ring
      omega
    exact (Nat.div_lt_iff_lt_mul hB_pos).mpr (lt_trans hrk hTB)
  · intro p _hp q _hq hflt
    have hrk_lt : rk p < rk q := by
      by_contra! hle
      have hdiv := Nat.div_le_div_right (c := B) hle
      dsimp [f] at hflt
      omega
    exact lt_of_rk_lt g hrk_lt
  · have hbin : ∀ i : ℕ, (T.filter (fun p => f p = i)).card ≤ B := by
      intro i
      have hmaps : Set.MapsTo rk ((T.filter (fun p => f p = i) : Finset ℝ²) : Set ℝ²)
          ((Finset.Ico (i * B) ((i + 1) * B) : Finset ℕ) : Set ℕ) := by
        intro p hp
        obtain ⟨_hpT, hfp⟩ := Finset.mem_filter.mp hp
        dsimp [f] at hfp
        have hdm := Nat.div_add_mod (rk p) B
        have hmod := Nat.mod_lt (rk p) hB_pos
        rw [hfp, Nat.mul_comm B i] at hdm
        have hb1 : (i + 1) * B = i * B + B := by ring
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hinj_sub : Set.InjOn rk ((T.filter (fun p => f p = i) : Finset ℝ²) : Set ℝ²) :=
        (rk_injOn hainj).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      have hle := Finset.card_le_card_of_injOn rk hmaps hinj_sub
      rw [Nat.card_Ico] at hle
      have hlen : (i + 1) * B - i * B = B := by
        have : (i + 1) * B = i * B + B := by ring
        omega
      omega
    have hsum : ∑ i ∈ Finset.range M, (T.filter (fun p => f p = i)).card ^ 2 ≤ M * B ^ 2 := by
      calc
        ∑ i ∈ Finset.range M, (T.filter (fun p => f p = i)).card ^ 2
          ≤ ∑ _i ∈ Finset.range M, B ^ 2 :=
            Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_left (hbin i) 2)
        _ = M * B ^ 2 := by simp
    have hmul_div : M * (T.card / M) ≤ T.card := Nat.mul_div_le T.card M
    have hMB : M * B ≤ 2 * T.card := by
      have h1 : M * B = M * (T.card / M) + M := by dsimp [B]; ring
      have h2 : M ≤ T.card := hNT
      omega
    have hsq : (M * B) ^ 2 ≤ (2 * T.card) ^ 2 := Nat.pow_le_pow_left hMB 2
    have h4s : 4 * s * (M * B ^ 2) ≤ T.card ^ 2 := by
      have hEq : 8 * (4 * s * (M * B ^ 2)) = (M * B) ^ 2 := by dsimp [M]; ring
      nlinarith
    exact le_trans (Nat.mul_le_mul_left (4 * s) hsum) h4s
