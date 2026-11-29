import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3
import Mathlib

/-!
# Linear 4-Partite Quadruple Exhaustion, Anchor Avoidance & 3-Direction Excision (`R3.H2.R1.H2.R1.H2.R3.H3.R3`)

Previously we needed an unconditional sub-quadratic bound `G.card < ε * V.card ^ 2` at arbitrary
`K : ℕ` and `0 < ε` for a family `G` of 4-point lines of `V` meeting four pairwise-disjoint classes
`U 0, U 1, U 2, U 3 ⊆ V` formed by double intersections of `B`-anchor lines (`B.card ^ 2 ≤ K * V.card`,
`NonCollinearFor 5 (V ∪ B)`), with arbitrary coordinate alignments (vertical, horizontal, and
unit-slope lines permitted), unnormalized point degrees, and raw line-level hypotheses.

This file proves unconditionally in Lean:
1. Degenerate anchor-budget discharge (`K = 0`): `B.card ^ 2 ≤ 0` forces `B = ∅`, hence every
   class `U i` and `G` itself are empty, closing `K = 0` for `N = 1`.
2. Off-diagonal Turán pair-packing discharge (`four_line_pair_bound`): `12 * G.card ≤ V.card * (V.card - 1)`,
   unconditionally closing the entire dense regime `ε ≥ 1 / 12` and restricting to `1 ≤ K`, `0 < ε < 1 / 12`.
3. Point-line incidence degree cap (`three_line_deg_bound`): every `p ∈ V` lies on at most
   `(V.card - 1) / 3` lines of `G`.
4. Complete `B`-anchor avoidance (`line_disjoint_B`): because `Disjoint V B`, `NonCollinearFor 5 (V ∪ B)`,
   and every `L ∈ G` already contains `4` points of `V`, no anchor `b ∈ B` can lie on any `L ∈ G`
   (otherwise `insert b (V.filter (· ∈ L))` gives `5` collinear points in `V ∪ B`).
5. Exact 4-class exhaustion and canonical linear 4-uniform hypergraph bijection (`class_inter_card_one`,
   `exhaust_four_points`): for every `L ∈ G` and `i : Fin 4`, `(U i).filter (· ∈ L)` has cardinality
   exactly `1`, so `L` corresponds bijectively to a 4-tuple `q : Fin 4 → ℝ²` with `q i ∈ U i`,
   `V.filter (· ∈ L) = Finset.univ.image q`, and any two distinct 4-tuples share at most one slot.
6. Full 3-direction line-injective excision (`vert_quads_le_card`, `horiz_quads_le_card`,
   `diag_quads_le_card`, `all_pairs_sep_of_pair01`), removing at most `3 * V.card` quadruples to
   guarantee simultaneous pairwise separation of `x₀`, `x₁`, and `x₀ - x₁` across all `i ≠ j : Fin 4`.

It now suffices to prove:
- `H1`: 4-slot simultaneous `(δ / 8) * |V|` minimum-degree core extraction on `Fin 4 → ℝ²`.
- `H2`: Refutation of a linear-sized (`4 * μ * |V|^2`), two-sided degree-pinched, `B`-avoiding,
  3-direction general-position linear 4-uniform hypergraph of anchor-intersection quadruples at
  `1 ≤ K` and `0 < μ < 1 / 192`.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3_H3_R3

open EuclideanGeometry Erdos101 Finset MvPolynomial
open scoped Classical BigOperators

/-- Simultaneous 4-slot minimum-degree core extraction on a family of 4-tuples in `V`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ (V : Finset ℝ²) (Q : Finset (Fin 4 → ℝ²)),
    (∀ q ∈ Q, ∀ i : Fin 4, q i ∈ V) →
    δ * (V.card : ℝ) ^ 2 ≤ (Q.card : ℝ) →
    ∃ Q' ⊆ Q, (δ / 2) * (V.card : ℝ) ^ 2 ≤ (Q'.card : ℝ) ∧
      ∀ q ∈ Q', ∀ i : Fin 4,
        (δ / 8) * (V.card : ℝ) ≤ ((Q'.filter (fun q' => q' i = q i)).card : ℝ)

/-- Refutation of a `4 * μ * |V|^2`-dense, two-sided degree-pinched, `B`-avoiding, 3-direction
general-position linear 4-uniform hypergraph on `U 0 × U 1 × U 2 × U 3` at `1 ≤ K` and
`0 < μ < 1 / 192`. -/
def H2 : Prop :=
  (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
    ∀ (p₀ v : ℝ²) (t₀ : ℝ), MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
    ∀ R : Finset ℝ,
      (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
  ∀ K : ℕ, 1 ≤ K → ∀ μ : ℝ, 0 < μ → μ < 1 / 192 → ∃ N : ℕ,
    ∀ V B : Finset ℝ², N ≤ V.card → Disjoint V B →
    NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) → B.card ^ 2 ≤ K * V.card →
    ∀ (χ : ℝ² → Fin 4 × Fin 4) (U : Fin 4 → Finset ℝ²),
    (∀ i, U i ⊆ V) → (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
    (∀ i, ∀ p ∈ U i, ∃ w : Fin 4 → ℝ²,
      (∀ j, w j ∈ B ∧ χ (w j) = (i, j)) ∧
      line[ℝ, w 0, w 1] ≠ line[ℝ, w 2, w 3] ∧ p ∈ line[ℝ, w 0, w 1] ∧ p ∈ line[ℝ, w 2, w 3]) →
    ∀ Q : Finset (Fin 4 → ℝ²),
      4 * μ * (V.card : ℝ) ^ 2 ≤ (Q.card : ℝ) →
      (∀ q ∈ Q, (∀ i : Fin 4, q i ∈ U i) ∧ Function.Injective q) →
      (∀ q₁ ∈ Q, ∀ q₂ ∈ Q, ∀ i j : Fin 4, i ≠ j → q₁ i = q₂ i → q₁ j = q₂ j → q₁ = q₂) →
      (∀ q ∈ Q, line[ℝ, q 0, q 1] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        V.filter (fun p => p ∈ line[ℝ, q 0, q 1]) = Finset.univ.image q) →
      (∀ q ∈ Q, ∀ b ∈ B, b ∉ line[ℝ, q 0, q 1]) →
      (∀ q ∈ Q, ∀ i j : Fin 4, i ≠ j →
        (q i) 0 ≠ (q j) 0 ∧ (q i) 1 ≠ (q j) 1 ∧
        (q i) 0 - (q i) 1 ≠ (q j) 0 - (q j) 1) →
      (∀ q ∈ Q, ∀ i : Fin 4,
        μ * (V.card : ℝ) ≤ ((Q.filter (fun q' => q' i = q i)).card : ℝ)) →
      (∀ p : ℝ², ∀ i : Fin 4,
        3 * (Q.filter (fun q' => q' i = p)).card ≤ V.card - 1) →
      False

lemma r2_ext {a b : ℝ²} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma filter_card_eq_ncard (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    (S.filter (fun p => p ∈ L)).card = ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp [and_comm]

lemma four_points_card {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  rw [filter_card_eq_ncard]
  exact hL.2

lemma line_through_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma four_line_pair_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * A.card ≤ S.card * (S.card - 1) := by
  let pairs : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun L => (S.filter (fun p => p ∈ L)).offDiag
  have hpairs_card (L : AffineSubspace ℝ ℝ²) (hL : L ∈ A) : (pairs L).card = 12 := by
    dsimp only [pairs]
    rw [Finset.offDiag_card, four_points_card (hA L hL)]
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairs := by
    intro L₁ hL₁ L₂ hL₂ hne
    apply Finset.disjoint_left.mpr
    intro u hu1 hu2
    obtain ⟨hp1, hq1, hpq⟩ := Finset.mem_offDiag.mp hu1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp hu2
    have e1 := line_through_four (hA L₁ (Finset.mem_coe.mp hL₁))
      (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2 hpq
    have e2 := line_through_four (hA L₂ (Finset.mem_coe.mp hL₂))
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2 hpq
    exact hne (e1.symm.trans e2)
  have hsub : A.biUnion pairs ⊆ S.offDiag := by
    intro u hu
    obtain ⟨L, _, huL⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨hp, hq, hpq⟩ := Finset.mem_offDiag.mp huL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hpq⟩
  calc
    12 * A.card = ∑ L ∈ A, (pairs L).card := by
      rw [Finset.sum_congr rfl hpairs_card, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (A.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * (S.card - 1) := by
      rw [Finset.offDiag_card]
      cases S.card with
      | zero => simp
      | succ n => simp [Nat.mul_succ]

lemma three_line_deg_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p : ℝ²} (hpS : p ∈ S) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  let Ap := A.filter (fun L => p ∈ L)
  let fib : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun q => q ∈ L)).erase p
  have hfib_card (L : AffineSubspace ℝ ℝ²) (hL : L ∈ Ap) : (fib L).card = 3 := by
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    have hp_in : p ∈ S.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hpS, hpL⟩
    dsimp only [fib]
    rw [Finset.card_erase_of_mem hp_in, four_points_card (hA L hLA)]
  have hdisj : (Ap : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint fib := by
    intro L₁ hL₁ L₂ hL₂ hne
    obtain ⟨hLA₁, hpL₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL₁)
    obtain ⟨hLA₂, hpL₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL₂)
    apply Finset.disjoint_left.mpr
    intro q hq₁ hq₂
    obtain ⟨hqp, hqS₁⟩ := Finset.mem_erase.mp hq₁
    obtain ⟨_, hqS₂⟩ := Finset.mem_erase.mp hq₂
    have e1 := line_through_four (hA L₁ hLA₁) hpL₁ (Finset.mem_filter.mp hqS₁).2 hqp.symm
    have e2 := line_through_four (hA L₂ hLA₂) hpL₂ (Finset.mem_filter.mp hqS₂).2 hqp.symm
    exact hne (e1.symm.trans e2)
  have hsub : Ap.biUnion fib ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqp, hqSL⟩ := Finset.mem_erase.mp hqL
    exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hqSL).1⟩
  calc
    3 * Ap.card = ∑ L ∈ Ap, (fib L).card := by
      rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Ap.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.erase p).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hpS

lemma collinear_line_pair (a c : ℝ²) : Collinear ℝ (line[ℝ, a, c] : Set ℝ²) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, c -ᵥ a, fun p hp => ?_⟩
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (SetLike.mem_coe.mp hp)
  rw [AffineMap.lineMap_apply] at hr
  exact ⟨r, hr.symm⟩

lemma line_disjoint_B {V B : Finset ℝ²} (hVB : Disjoint V B)
    (hnc : NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²))
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    ∀ b ∈ B, b ∉ L := by
  intro b hbB hbL
  let F₄ := V.filter (fun p => p ∈ L)
  have hF₄_card : F₄.card = 4 := four_points_card hL
  have hb_not_V : b ∉ V := Finset.disjoint_right.mp hVB hbB
  have hb_not_F₄ : b ∉ F₄ := fun hm => hb_not_V (Finset.mem_filter.mp hm).1
  let F₅ := insert b F₄
  have hF₅_card : F₅.card = 5 := by
    rw [Finset.card_insert_of_notMem hb_not_F₄, hF₄_card]
  have hF₅_sub_VB : (F₅ : Set ℝ²) ⊆ ((V ∪ B : Finset ℝ²) : Set ℝ²) := by
    intro x hx
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx4
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _ hbB)
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_filter.mp hx4).1)
  have hF₅_ncard : (F₅ : Set ℝ²).ncard = 5 := by
    rw [Set.ncard_coe_finset, hF₅_card]
  obtain ⟨⟨a, _, c, _, _, hLac⟩, _⟩ := hL
  have hF₅_sub_L : (F₅ : Set ℝ²) ⊆ (line[ℝ, a, c] : Set ℝ²) := by
    intro x hx
    rw [hLac]
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx4
    · exact hbL
    · exact (Finset.mem_filter.mp hx4).2
  have hcol : Collinear ℝ (F₅ : Set ℝ²) :=
    Collinear.subset hF₅_sub_L (collinear_line_pair a c)
  exact hnc (F₅ : Set ℝ²) hF₅_sub_VB F₅.finite_toSet hF₅_ncard hcol

lemma class_inter_card_one_and_exhaust {V : Finset ℝ²} {U : Fin 4 → Finset ℝ²}
    (hUV : ∀ i, U i ⊆ V) (hUdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    {L : AffineSubspace ℝ ℝ²} (hL4 : L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (hhit : ∀ i, ∃ p ∈ U i, p ∈ L) :
    (∀ i : Fin 4, ((U i).filter (fun p => p ∈ L)).card = 1) ∧
      Finset.univ.biUnion (fun i : Fin 4 => (U i).filter (fun p => p ∈ L)) =
        V.filter (fun p => p ∈ L) := by
  let C : Fin 4 → Finset ℝ² := fun i => (U i).filter (fun p => p ∈ L)
  have hge1 : ∀ i : Fin 4, 1 ≤ (C i).card := by
    intro i
    obtain ⟨p, hpU, hpL⟩ := hhit i
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpU, hpL⟩⟩
  have hdisjC : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint C := by
    intro i _ j _ hij
    exact (hUdisj i j hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsub : Finset.univ.biUnion C ⊆ V.filter (fun p => p ∈ L) := by
    intro p hp
    obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hpU, hpL⟩ := Finset.mem_filter.mp hpi
    exact Finset.mem_filter.mpr ⟨hUV i hpU, hpL⟩
  have hsum_le : ∑ i : Fin 4, (C i).card ≤ 4 := by
    calc
      ∑ i : Fin 4, (C i).card = (Finset.univ.biUnion C).card := (Finset.card_biUnion hdisjC).symm
      _ ≤ (V.filter (fun p => p ∈ L)).card := Finset.card_le_card hsub
      _ = 4 := four_points_card hL4
  rw [Fin.sum_univ_four] at hsum_le
  have h0 := hge1 0
  have h1 := hge1 1
  have h2 := hge1 2
  have h3 := hge1 3
  have hc0 : (C 0).card = 1 := by omega
  have hc1 : (C 1).card = 1 := by omega
  have hc2 : (C 2).card = 1 := by omega
  have hc3 : (C 3).card = 1 := by omega
  have hall : ∀ i : Fin 4, (C i).card = 1 := by
    intro i; fin_cases i <;> assumption
  refine ⟨hall, Finset.eq_of_subset_of_card_le hsub ?_⟩
  rw [Finset.card_biUnion hdisjC, four_points_card hL4, Fin.sum_univ_four, hc0, hc1, hc2, hc3]

lemma mem_line_of_det_zero_nonvert {x y z : ℝ²} (hxy0 : x 0 ≠ y 0)
    (hdet : (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0) = 0) :
    z ∈ line[ℝ, x, y] := by
  have hdx : y 0 - x 0 ≠ 0 := sub_ne_zero.mpr hxy0.symm
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨(z 0 - x 0) / (y 0 - x 0), ?_⟩
  rw [AffineMap.lineMap_apply_module']
  apply r2_ext
  · change (z 0 - x 0) / (y 0 - x 0) * (y 0 - x 0) + x 0 = z 0
    field_simp [hdx]
    ring
  · change (z 0 - x 0) / (y 0 - x 0) * (y 1 - x 1) + x 1 = z 1
    field_simp [hdx]
    linarith

lemma mem_line_of_det_zero_nonhoriz {x y z : ℝ²} (hxy1 : x 1 ≠ y 1)
    (hdet : (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0) = 0) :
    z ∈ line[ℝ, x, y] := by
  have hdy : y 1 - x 1 ≠ 0 := sub_ne_zero.mpr hxy1.symm
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨(z 1 - x 1) / (y 1 - x 1), ?_⟩
  rw [AffineMap.lineMap_apply_module']
  apply r2_ext
  · change (z 1 - x 1) / (y 1 - x 1) * (y 0 - x 0) + x 0 = z 0
    field_simp [hdy]
    linarith
  · change (z 1 - x 1) / (y 1 - x 1) * (y 1 - x 1) + x 1 = z 1
    field_simp [hdy]
    ring

lemma vert_quads_le_card {V : Finset ℝ²} {Q₀ : Finset (Fin 4 → ℝ²)}
    (hV : ∀ q ∈ Q₀, q 0 ∈ V)
    (hinj : (Q₀ : Set (Fin 4 → ℝ²)).InjOn (fun q => line[ℝ, q 0, q 1]))
    (hne : ∀ q ∈ Q₀, q 0 ≠ q 1) :
    (Q₀.filter (fun q => (q 0) 0 = (q 1) 0)).card ≤ V.card := by
  let Bv := Q₀.filter (fun q => (q 0) 0 = (q 1) 0)
  have hv1 : ∀ q ∈ Bv, (q 0) 1 ≠ (q 1) 1 := by
    intro q hq h1
    obtain ⟨hqQ, hq0⟩ := Finset.mem_filter.mp hq
    exact hne q hqQ (r2_ext hq0 h1)
  have hle : Bv.card ≤ (V.image (fun p : ℝ² => p 0)).card := by
    refine Finset.card_le_card_of_injOn (fun q : Fin 4 → ℝ² => (q 0) 0) ?_ ?_
    · intro q hq
      obtain ⟨hqQ, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q 0, hV q hqQ, rfl⟩)
    · intro q₁ hq₁ q₂ hq₂ heq
      dsimp only at heq
      have hq₁B : q₁ ∈ Bv := Finset.mem_coe.mp hq₁
      have hq₂B : q₂ ∈ Bv := Finset.mem_coe.mp hq₂
      obtain ⟨hq₁Q, hq₁0⟩ := Finset.mem_filter.mp hq₁B
      obtain ⟨hq₂Q, hq₂0⟩ := Finset.mem_filter.mp hq₂B
      have h1_on : q₂ 0 ∈ line[ℝ, q₁ 0, q₁ 1] :=
        mem_line_of_det_zero_nonhoriz (hv1 q₁ hq₁B) (by rw [← hq₁0, ← heq]; ring)
      have h2_on : q₂ 1 ∈ line[ℝ, q₁ 0, q₁ 1] :=
        mem_line_of_det_zero_nonhoriz (hv1 q₁ hq₁B) (by rw [← hq₁0, ← hq₂0, ← heq]; ring)
      have hline : line[ℝ, q₂ 0, q₂ 1] = line[ℝ, q₁ 0, q₁ 1] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne h1_on h2_on (hne q₂ hq₂Q)
      exact hinj (Finset.mem_coe.mpr hq₁Q) (Finset.mem_coe.mpr hq₂Q) hline.symm
  exact hle.trans Finset.card_image_le

lemma horiz_quads_le_card {V : Finset ℝ²} {Q₁ : Finset (Fin 4 → ℝ²)}
    (hV : ∀ q ∈ Q₁, q 0 ∈ V)
    (hinj : (Q₁ : Set (Fin 4 → ℝ²)).InjOn (fun q => line[ℝ, q 0, q 1]))
    (h0 : ∀ q ∈ Q₁, (q 0) 0 ≠ (q 1) 0) :
    (Q₁.filter (fun q => (q 0) 1 = (q 1) 1)).card ≤ V.card := by
  let Bh := Q₁.filter (fun q => (q 0) 1 = (q 1) 1)
  have hle : Bh.card ≤ (V.image (fun p : ℝ² => p 1)).card := by
    refine Finset.card_le_card_of_injOn (fun q : Fin 4 → ℝ² => (q 0) 1) ?_ ?_
    · intro q hq
      obtain ⟨hqQ, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q 0, hV q hqQ, rfl⟩)
    · intro q₁ hq₁ q₂ hq₂ heq
      dsimp only at heq
      obtain ⟨hq₁Q, hq₁1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)
      obtain ⟨hq₂Q, hq₂1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)
      have h1_on : q₂ 0 ∈ line[ℝ, q₁ 0, q₁ 1] :=
        mem_line_of_det_zero_nonvert (h0 q₁ hq₁Q) (by rw [← hq₁1, ← heq]; ring)
      have h2_on : q₂ 1 ∈ line[ℝ, q₁ 0, q₁ 1] :=
        mem_line_of_det_zero_nonvert (h0 q₁ hq₁Q) (by rw [← hq₁1, ← hq₂1, ← heq]; ring)
      have hne₂ : q₂ 0 ≠ q₂ 1 := fun hEq => h0 q₂ hq₂Q (congrArg (fun u => u 0) hEq)
      have hline : line[ℝ, q₂ 0, q₂ 1] = line[ℝ, q₁ 0, q₁ 1] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne h1_on h2_on hne₂
      exact hinj (Finset.mem_coe.mpr hq₁Q) (Finset.mem_coe.mpr hq₂Q) hline.symm
  exact hle.trans Finset.card_image_le

lemma diag_quads_le_card {V : Finset ℝ²} {Q₁ : Finset (Fin 4 → ℝ²)}
    (hV : ∀ q ∈ Q₁, q 0 ∈ V)
    (hinj : (Q₁ : Set (Fin 4 → ℝ²)).InjOn (fun q => line[ℝ, q 0, q 1]))
    (h0 : ∀ q ∈ Q₁, (q 0) 0 ≠ (q 1) 0) :
    (Q₁.filter (fun q => (q 0) 0 - (q 0) 1 = (q 1) 0 - (q 1) 1)).card ≤ V.card := by
  let Bd := Q₁.filter (fun q => (q 0) 0 - (q 0) 1 = (q 1) 0 - (q 1) 1)
  have hle : Bd.card ≤ (V.image (fun p : ℝ² => p 0 - p 1)).card := by
    refine Finset.card_le_card_of_injOn (fun q : Fin 4 → ℝ² => (q 0) 0 - (q 0) 1) ?_ ?_
    · intro q hq
      obtain ⟨hqQ, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q 0, hV q hqQ, rfl⟩)
    · intro q₁ hq₁ q₂ hq₂ heq
      dsimp only at heq
      obtain ⟨hq₁Q, hq₁d⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)
      obtain ⟨hq₂Q, hq₂d⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)
      have hd1 : (q₁ 1) 1 = (q₁ 1) 0 - ((q₁ 0) 0 - (q₁ 0) 1) := by linarith
      have hd20 : (q₂ 0) 1 = (q₂ 0) 0 - ((q₁ 0) 0 - (q₁ 0) 1) := by linarith
      have hd21 : (q₂ 1) 1 = (q₂ 1) 0 - ((q₁ 0) 0 - (q₁ 0) 1) := by linarith
      have h1_on : q₂ 0 ∈ line[ℝ, q₁ 0, q₁ 1] :=
        mem_line_of_det_zero_nonvert (h0 q₁ hq₁Q) (by rw [hd1, hd20]; ring)
      have h2_on : q₂ 1 ∈ line[ℝ, q₁ 0, q₁ 1] :=
        mem_line_of_det_zero_nonvert (h0 q₁ hq₁Q) (by rw [hd1, hd21]; ring)
      have hne₂ : q₂ 0 ≠ q₂ 1 := fun hEq => h0 q₂ hq₂Q (congrArg (fun u => u 0) hEq)
      have hline : line[ℝ, q₂ 0, q₂ 1] = line[ℝ, q₁ 0, q₁ 1] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne h1_on h2_on hne₂
      exact hinj (Finset.mem_coe.mpr hq₁Q) (Finset.mem_coe.mpr hq₂Q) hline.symm
  exact hle.trans Finset.card_image_le

lemma all_pairs_sep_of_pair01 {q : Fin 4 → ℝ²}
    (hmem : ∀ i : Fin 4, q i ∈ line[ℝ, q 0, q 1])
    (hinj : Function.Injective q)
    (h0 : (q 0) 0 ≠ (q 1) 0) (h1 : (q 0) 1 ≠ (q 1) 1)
    (hd : (q 0) 0 - (q 0) 1 ≠ (q 1) 0 - (q 1) 1) :
    ∀ i j : Fin 4, i ≠ j →
      (q i) 0 ≠ (q j) 0 ∧ (q i) 1 ≠ (q j) 1 ∧ (q i) 0 - (q i) 1 ≠ (q j) 0 - (q j) 1 := by
  intro i j hij
  obtain ⟨ti, hti⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hmem i)
  obtain ⟨tj, htj⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hmem j)
  rw [AffineMap.lineMap_apply_module'] at hti htj
  have hi0 : (q i) 0 = ti * ((q 1) 0 - (q 0) 0) + (q 0) 0 := congrArg (fun u : ℝ² => u 0) hti.symm
  have hi1 : (q i) 1 = ti * ((q 1) 1 - (q 0) 1) + (q 0) 1 := congrArg (fun u : ℝ² => u 1) hti.symm
  have hj0 : (q j) 0 = tj * ((q 1) 0 - (q 0) 0) + (q 0) 0 := congrArg (fun u : ℝ² => u 0) htj.symm
  have hj1 : (q j) 1 = tj * ((q 1) 1 - (q 0) 1) + (q 0) 1 := congrArg (fun u : ℝ² => u 1) htj.symm
  have hdt : ti - tj ≠ 0 := by
    intro hzero
    have hteq : ti = tj := sub_eq_zero.mp hzero
    apply hij (hinj ?_)
    rw [← hti, ← htj, hteq]
  refine ⟨?_, ?_, ?_⟩
  · intro heq0
    have hprod : (ti - tj) * ((q 1) 0 - (q 0) 0) = 0 := by linarith
    exact mul_ne_zero hdt (sub_ne_zero.mpr h0.symm) hprod
  · intro heq1
    have hprod : (ti - tj) * ((q 1) 1 - (q 0) 1) = 0 := by linarith
    exact mul_ne_zero hdt (sub_ne_zero.mpr h1.symm) hprod
  · intro heqd
    have hprod : (ti - tj) * (((q 1) 0 - (q 1) 1) - ((q 0) 0 - (q 0) 1)) = 0 := by linarith
    exact mul_ne_zero hdt (sub_ne_zero.mpr hd.symm) hprod

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3.H3 := by
  intro hpeel hrefute _hL4B hpoly K ε hε
  by_cases hK0 : K = 0
  · refine ⟨1, ?_⟩
    intro V B hV1 _ _ hBK χ U _ _ hUwit G hG
    subst hK0
    have hB0 : B.card = 0 := by nlinarith
    have hBempty : B = ∅ := Finset.card_eq_zero.mp hB0
    have hGempty : G = ∅ := by
      by_contra hGne
      obtain ⟨L, hL⟩ := Finset.nonempty_iff_ne_empty.mpr hGne
      obtain ⟨p, hpU0, _⟩ := (hG L hL).2 0
      obtain ⟨w, hw, _, _, _⟩ := hUwit 0 p hpU0
      have hwB : w 0 ∈ B := (hw 0).1
      rw [hBempty] at hwB
      exact Finset.notMem_empty _ hwB
    rw [hGempty, Finset.card_empty, Nat.cast_zero]
    have hVpos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hV1)
    positivity
  · have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK0
    by_cases hε_ge : 1 / 12 ≤ ε
    · refine ⟨1, ?_⟩
      intro V B hV1 _ _ _ _ _ _ _ _ G hG
      have h12 : 12 * G.card ≤ V.card * (V.card - 1) :=
        four_line_pair_bound (fun L hL => (hG L hL).1)
      have hlt_sq : 12 * G.card < V.card ^ 2 := by
        have hsub_lt : V.card - 1 < V.card := by omega
        have hmul : V.card * (V.card - 1) < V.card * V.card :=
          Nat.mul_lt_mul_of_pos_left hsub_lt (by omega)
        linarith [show V.card * V.card = V.card ^ 2 by ring]
      have hltR : (12 : ℝ) * (G.card : ℝ) < (V.card : ℝ) ^ 2 := by exact_mod_cast hlt_sq
      nlinarith
    · have hε_lt : ε < 1 / 12 := lt_of_not_ge hε_ge
      let μ : ℝ := ε / 16
      have hμ_pos : 0 < μ := by dsimp [μ]; positivity
      have hμ_lt : μ < 1 / 192 := by dsimp [μ]; linarith
      obtain ⟨N₂, hN₂⟩ := hrefute hpoly K hK1 μ hμ_pos hμ_lt
      let N₀ : ℕ := max 1 (Nat.ceil (6 / ε) + 1)
      refine ⟨max N₀ N₂, ?_⟩
      intro V B hV hVB hnc hBK χ U hUV hUdisj hUwit G hG
      by_contra hGge
      push Not at hGge
      have hVN0 : N₀ ≤ V.card := (le_max_left N₀ N₂).trans hV
      have hVN2 : N₂ ≤ V.card := (le_max_right N₀ N₂).trans hV
      have hVceil : Nat.ceil (6 / ε) + 1 ≤ V.card := (le_max_right 1 _).trans hVN0
      let quadOf : AffineSubspace ℝ ℝ² → (Fin 4 → ℝ²) := fun L i =>
        if h : ((U i).filter (fun p => p ∈ L)).Nonempty then h.choose else 0
      have hquad_spec : ∀ L ∈ G,
          (∀ i : Fin 4, quadOf L i ∈ U i ∧ quadOf L i ∈ L) ∧
          (∀ i : Fin 4, (U i).filter (fun p => p ∈ L) = {quadOf L i}) ∧
          Function.Injective (quadOf L) ∧
          line[ℝ, quadOf L 0, quadOf L 1] = L ∧
          V.filter (fun p => p ∈ L) = Finset.univ.image (quadOf L) := by
        intro L hLG
        obtain ⟨hL4, hhit⟩ := hG L hLG
        obtain ⟨hc1, hexh⟩ := class_inter_card_one_and_exhaust hUV hUdisj hL4 hhit
        have hmem_each : ∀ i : Fin 4, quadOf L i ∈ U i ∧ quadOf L i ∈ L := by
          intro i
          have hne_i : ((U i).filter (fun p => p ∈ L)).Nonempty :=
            Finset.card_pos.mp (by rw [hc1 i]; exact Nat.zero_lt_one)
          have hch : hne_i.choose ∈ (U i).filter (fun p => p ∈ L) := hne_i.choose_spec
          have heq : quadOf L i = hne_i.choose := dif_pos hne_i
          rw [heq]
          exact Finset.mem_filter.mp hch
        have hsing_each : ∀ i : Fin 4, (U i).filter (fun p => p ∈ L) = {quadOf L i} := by
          intro i
          obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp (hc1 i)
          have hq_in : quadOf L i ∈ (U i).filter (fun p => p ∈ L) :=
            Finset.mem_filter.mpr (hmem_each i)
          rw [hp₀] at hq_in ⊢
          rw [Finset.mem_singleton.mp hq_in]
        have hinj_q : Function.Injective (quadOf L) := by
          intro i j hij_eq
          by_contra hij_ne
          have hiU : quadOf L i ∈ U i := (hmem_each i).1
          have hjU : quadOf L i ∈ U j := hij_eq ▸ (hmem_each j).1
          exact Finset.disjoint_left.mp (hUdisj i j hij_ne) hiU hjU
        have h01_ne : quadOf L 0 ≠ quadOf L 1 := fun hEq => absurd (hinj_q hEq) (by decide)
        have hline_eq : line[ℝ, quadOf L 0, quadOf L 1] = L :=
          line_through_four hL4 (hmem_each 0).2 (hmem_each 1).2 h01_ne
        have himg_eq : V.filter (fun p => p ∈ L) = Finset.univ.image (quadOf L) := by
          rw [← hexh]
          ext p
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨i, hp⟩
            rw [hsing_each i] at hp
            exact ⟨i, (Finset.mem_singleton.mp hp).symm⟩
          · rintro ⟨i, rfl⟩
            refine ⟨i, ?_⟩
            rw [hsing_each i]
            exact Finset.mem_singleton_self _
        exact ⟨hmem_each, hsing_each, hinj_q, hline_eq, himg_eq⟩
      have hquad_inj : (G : Set (AffineSubspace ℝ ℝ²)).InjOn quadOf := by
        intro L₁ hL₁ L₂ hL₂ hqeq
        have e1 := (hquad_spec L₁ (Finset.mem_coe.mp hL₁)).2.2.2.1
        have e2 := (hquad_spec L₂ (Finset.mem_coe.mp hL₂)).2.2.2.1
        rw [← e1, ← e2, hqeq]
      let Q₀ := G.image quadOf
      have hQ₀_card : Q₀.card = G.card := Finset.card_image_of_injOn hquad_inj
      have hQ₀_line_inj : (Q₀ : Set (Fin 4 → ℝ²)).InjOn (fun q => line[ℝ, q 0, q 1]) := by
        intro q₁ hq₁ q₂ hq₂ hleq
        obtain ⟨L₁, hL₁G, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq₁)
        obtain ⟨L₂, hL₂G, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq₂)
        dsimp only at hleq
        rw [(hquad_spec L₁ hL₁G).2.2.2.1, (hquad_spec L₂ hL₂G).2.2.2.1] at hleq
        rw [hleq]
      have hQ₀_V : ∀ q ∈ Q₀, ∀ i : Fin 4, q i ∈ V := by
        intro q hq i
        obtain ⟨L, hLG, rfl⟩ := Finset.mem_image.mp hq
        exact hUV i ((hquad_spec L hLG).1 i).1
      have hQ₀_ne01 : ∀ q ∈ Q₀, q 0 ≠ q 1 := by
        intro q hq hEq
        obtain ⟨L, hLG, rfl⟩ := Finset.mem_image.mp hq
        exact absurd ((hquad_spec L hLG).2.2.1 hEq) (by decide)
      let Bv := Q₀.filter (fun q => (q 0) 0 = (q 1) 0)
      let Q_nv := Q₀.filter (fun q => ¬ (q 0) 0 = (q 1) 0)
      have hpartV : Bv.card + Q_nv.card = Q₀.card :=
        Finset.card_filter_add_card_filter_not _
      have hBv_le : Bv.card ≤ V.card :=
        vert_quads_le_card (fun q hq => hQ₀_V q hq 0) hQ₀_line_inj hQ₀_ne01
      have hQnv_sub : Q_nv ⊆ Q₀ := Finset.filter_subset _ _
      have hinj_nv : (Q_nv : Set (Fin 4 → ℝ²)).InjOn (fun q => line[ℝ, q 0, q 1]) :=
        hQ₀_line_inj.mono (Finset.coe_subset.mpr hQnv_sub)
      have h0_nv : ∀ q ∈ Q_nv, (q 0) 0 ≠ (q 1) 0 :=
        fun _ hq => (Finset.mem_filter.mp hq).2
      let Bh := Q_nv.filter (fun q => (q 0) 1 = (q 1) 1)
      let Bd := Q_nv.filter (fun q => (q 0) 0 - (q 0) 1 = (q 1) 0 - (q 1) 1)
      let Q₁ := Q_nv.filter (fun q =>
        (q 0) 1 ≠ (q 1) 1 ∧ (q 0) 0 - (q 0) 1 ≠ (q 1) 0 - (q 1) 1)
      have hQ₁_sub_nv : Q₁ ⊆ Q_nv := Finset.filter_subset _ _
      have hQ₁_sub : Q₁ ⊆ Q₀ := hQ₁_sub_nv.trans hQnv_sub
      have hcov_nv : Q_nv ⊆ Q₁ ∪ (Bh ∪ Bd) := by
        intro q hq
        by_cases hh : (q 0) 1 = (q 1) 1
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hh⟩))
        · by_cases hd : (q 0) 0 - (q 0) 1 = (q 1) 0 - (q 1) 1
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hd⟩))
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hh, hd⟩)
      have hBh_le : Bh.card ≤ V.card :=
        horiz_quads_le_card (fun q hq => hQ₀_V q (hQnv_sub hq) 0) hinj_nv h0_nv
      have hBd_le : Bd.card ≤ V.card :=
        diag_quads_le_card (fun q hq => hQ₀_V q (hQnv_sub hq) 0) hinj_nv h0_nv
      have hcard_cov : Q₀.card ≤ Q₁.card + 3 * V.card := by
        have hnv : Q_nv.card ≤ Q₁.card + 2 * V.card := by
          calc
            Q_nv.card ≤ (Q₁ ∪ (Bh ∪ Bd)).card := Finset.card_le_card hcov_nv
            _ ≤ Q₁.card + (Bh ∪ Bd).card := Finset.card_union_le _ _
            _ ≤ Q₁.card + (Bh.card + Bd.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
            _ ≤ Q₁.card + 2 * V.card := by omega
        omega
      have hceil : 6 / ε ≤ (V.card : ℝ) := by
        calc
          6 / ε ≤ (Nat.ceil (6 / ε) : ℝ) := Nat.le_ceil _
          _ ≤ ((Nat.ceil (6 / ε) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ 1
          _ ≤ (V.card : ℝ) := by exact_mod_cast hVceil
      have h6_le : 6 ≤ ε * (V.card : ℝ) := by
        have h' : 6 ≤ (V.card : ℝ) * ε := (div_le_iff₀ hε).mp hceil
        linarith
      have h3V_le : 3 * (V.card : ℝ) ≤ (ε / 2) * (V.card : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right h6_le (Nat.cast_nonneg V.card)
        linarith [show ε * (V.card : ℝ) * (V.card : ℝ) = ε * (V.card : ℝ) ^ 2 by ring]
      have hQ₁_dense : (ε / 2) * (V.card : ℝ) ^ 2 ≤ (Q₁.card : ℝ) := by
        have hcovR : (Q₀.card : ℝ) ≤ (Q₁.card : ℝ) + 3 * (V.card : ℝ) := by exact_mod_cast hcard_cov
        rw [hQ₀_card] at hcovR
        linarith
      obtain ⟨Q, hQQ₁, hQ_card_half, hQ_min_deg⟩ :=
        hpeel (ε / 2) (by positivity) V Q₁ (fun q hq i => hQ₀_V q (hQ₁_sub hq) i) hQ₁_dense
      have hQQ₀ : Q ⊆ Q₀ := hQQ₁.trans hQ₁_sub
      have hQ_dense : 4 * μ * (V.card : ℝ) ^ 2 ≤ (Q.card : ℝ) := by
        have h4 : 4 * μ = (ε / 2) / 2 := by dsimp [μ]; ring
        rw [h4]
        exact hQ_card_half
      have hQ_classes : ∀ q ∈ Q, (∀ i : Fin 4, q i ∈ U i) ∧ Function.Injective q := by
        intro q hq
        obtain ⟨L, hLG, rfl⟩ := Finset.mem_image.mp (hQQ₀ hq)
        exact ⟨fun i => ((hquad_spec L hLG).1 i).1, (hquad_spec L hLG).2.2.1⟩
      have hQ_linear : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, ∀ i j : Fin 4,
          i ≠ j → q₁ i = q₂ i → q₁ j = q₂ j → q₁ = q₂ := by
        intro q₁ hq₁ q₂ hq₂ i j hij heqi heqj
        obtain ⟨L₁, hL₁G, rfl⟩ := Finset.mem_image.mp (hQQ₀ hq₁)
        obtain ⟨L₂, hL₂G, rfl⟩ := Finset.mem_image.mp (hQQ₀ hq₂)
        have hqi_ne_qj : quadOf L₁ i ≠ quadOf L₁ j :=
          fun hEq => hij ((hquad_spec L₁ hL₁G).2.2.1 hEq)
        have hl1 : line[ℝ, quadOf L₁ i, quadOf L₁ j] = L₁ :=
          line_through_four (hG L₁ hL₁G).1
            ((hquad_spec L₁ hL₁G).1 i).2 ((hquad_spec L₁ hL₁G).1 j).2 hqi_ne_qj
        have hl2 : line[ℝ, quadOf L₁ i, quadOf L₁ j] = L₂ := by
          rw [heqi, heqj]
          exact line_through_four (hG L₂ hL₂G).1
            ((hquad_spec L₂ hL₂G).1 i).2 ((hquad_spec L₂ hL₂G).1 j).2
            (by rw [← heqi, ← heqj]; exact hqi_ne_qj)
        rw [hl1.symm.trans hl2]
      have hQ_exhaust : ∀ q ∈ Q, line[ℝ, q 0, q 1] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          V.filter (fun p => p ∈ line[ℝ, q 0, q 1]) = Finset.univ.image q := by
        intro q hq
        obtain ⟨L, hLG, rfl⟩ := Finset.mem_image.mp (hQQ₀ hq)
        rw [(hquad_spec L hLG).2.2.2.1]
        exact ⟨(hG L hLG).1, (hquad_spec L hLG).2.2.2.2⟩
      have hQ_noB : ∀ q ∈ Q, ∀ b ∈ B, b ∉ line[ℝ, q 0, q 1] := by
        intro q hq
        exact line_disjoint_B hVB hnc (hQ_exhaust q hq).1
      have hQ_sep : ∀ q ∈ Q, ∀ i j : Fin 4, i ≠ j →
          (q i) 0 ≠ (q j) 0 ∧ (q i) 1 ≠ (q j) 1 ∧ (q i) 0 - (q i) 1 ≠ (q j) 0 - (q j) 1 := by
        intro q hq
        obtain ⟨hq_nv, hne1, hne_diag⟩ := Finset.mem_filter.mp (hQQ₁ hq)
        obtain ⟨hq0, hne0⟩ := Finset.mem_filter.mp hq_nv
        obtain ⟨L, hLG, rfl⟩ := Finset.mem_image.mp hq0
        have hmem_line : ∀ i : Fin 4, quadOf L i ∈ line[ℝ, quadOf L 0, quadOf L 1] := by
          intro i
          rw [(hquad_spec L hLG).2.2.2.1]
          exact ((hquad_spec L hLG).1 i).2
        exact all_pairs_sep_of_pair01 hmem_line (hquad_spec L hLG).2.2.1 hne0 hne1 hne_diag
      have hQ_low : ∀ q ∈ Q, ∀ i : Fin 4,
          μ * (V.card : ℝ) ≤ ((Q.filter (fun q' => q' i = q i)).card : ℝ) := by
        intro q hq i
        have h8 : μ = (ε / 2) / 8 := by dsimp [μ]; ring
        rw [h8]
        exact hQ_min_deg q hq i
      have hQ_high : ∀ p : ℝ², ∀ i : Fin 4,
          3 * (Q.filter (fun q' => q' i = p)).card ≤ V.card - 1 := by
        intro p i
        by_cases hpV : p ∈ V
        · have hle_G : (Q.filter (fun q' => q' i = p)).card ≤ (G.filter (fun L => p ∈ L)).card := by
            refine Finset.card_le_card_of_injOn (fun q' : Fin 4 → ℝ² => line[ℝ, q' 0, q' 1]) ?_ ?_
            · intro q' hq'
              obtain ⟨hq'Q, hq'p⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
              obtain ⟨L, hLG, rfl⟩ := Finset.mem_image.mp (hQQ₀ hq'Q)
              dsimp only
              rw [(hquad_spec L hLG).2.2.2.1]
              refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hLG, ?_⟩)
              rw [← hq'p]
              exact ((hquad_spec L hLG).1 i).2
            · intro q₁ hq₁ q₂ hq₂ hleq
              obtain ⟨hq₁Q, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)
              obtain ⟨hq₂Q, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)
              exact hQ₀_line_inj
                (Finset.mem_coe.mpr (hQQ₀ hq₁Q))
                (Finset.mem_coe.mpr (hQQ₀ hq₂Q)) hleq
          calc
            3 * (Q.filter (fun q' => q' i = p)).card ≤ 3 * (G.filter (fun L => p ∈ L)).card :=
              Nat.mul_le_mul_left 3 hle_G
            _ ≤ V.card - 1 := three_line_deg_bound (fun L hL => (hG L hL).1) hpV
        · have hempty : Q.filter (fun q' => q' i = p) = ∅ := by
            refine Finset.filter_eq_empty_iff.mpr (fun q' hq'Q heqp => ?_)
            exact hpV (heqp ▸ hQ₀_V q' (hQQ₀ hq'Q) i)
          rw [hempty, Finset.card_empty, Nat.mul_zero]
          exact Nat.zero_le _
      exact hN₂ V B hVN2 hVB hnc hBK χ U hUV hUdisj hUwit Q
        hQ_dense hQ_classes hQ_linear hQ_exhaust hQ_noB hQ_sep hQ_low hQ_high

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3_H3_R3
