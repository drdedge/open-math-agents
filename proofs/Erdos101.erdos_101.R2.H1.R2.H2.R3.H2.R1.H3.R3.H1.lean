import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R3
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R1.H3.R3.H1`

Partition the non-vertical rainbow four-point lines `A` into three classes according to the real
projective cyclic order of `(P L 0, P L 1, P L 2, P L 3)`, measured by whether the cross-ratio
`cr L = (τ₂ * (1 - τ₃)) / ((1 - τ₂) * τ₃)` lies in `(-∞, 0)`, `(0, 1)`, or `(1, +∞)`.
By pigeonhole one class `B ⊆ A` satisfies `A.card ≤ 3 * B.card`. On any non-collinear triangle
`{x, y, z}` (`D x y z ≠ 0`), vanishing of the three opposite fourth-point determinants forces
`cr L = -X`, `(1 + X) * cr M = 1`, and `X * cr N = 1 + X` where `X = (t * (1 - u)) / ((1 - t) * v)`.
The anharmonic orbit `{-X, 1 / (1 + X), (1 + X) / X}` meets each of `(-∞, 0)`, `(0, 1)`, `(1, +∞)`
at most once, so `m ≤ 1`.
-/

namespace OMA.ProjectiveOrderTransversals

open EuclideanGeometry Finset
open scoped Classical

private lemma r2_ext {a b : ℝ²} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma barycentric_of_mem_line {x y z : ℝ²} (hxy0 : x 0 ≠ y 0) (hz : z ∈ line[ℝ, x, y]) :
    let s := (z 0 - x 0) / (y 0 - x 0)
    z = (1 - s) • x + s • y := by
  dsimp only
  have hdx : y 0 - x 0 ≠ 0 := sub_ne_zero.mpr hxy0.symm
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  rw [AffineMap.lineMap_apply_module']
  have hr : r = (r * (y 0 - x 0) + x 0 - x 0) / (y 0 - x 0) := by
    field_simp [hdx]
    ring
  apply r2_ext
  · change r * (y 0 - x 0) + x 0 =
      (1 - (r * (y 0 - x 0) + x 0 - x 0) / (y 0 - x 0)) * x 0 +
        (r * (y 0 - x 0) + x 0 - x 0) / (y 0 - x 0) * y 0
    rw [← hr]
    ring
  · change r * (y 1 - x 1) + x 1 =
      (1 - (r * (y 0 - x 0) + x 0 - x 0) / (y 0 - x 0)) * x 1 +
        (r * (y 0 - x 0) + x 0 - x 0) / (y 0 - x 0) * y 1
    rw [← hr]
    ring

private lemma param_unique {x y z : ℝ²} (hxy0 : x 0 ≠ y 0) {t : ℝ}
    (hz : z = (1 - t) • x + t • y) :
    t = (z 0 - x 0) / (y 0 - x 0) := by
  have hdx : y 0 - x 0 ≠ 0 := sub_ne_zero.mpr hxy0.symm
  have h0 : z 0 = (1 - t) * x 0 + t * y 0 := congrArg (fun p : ℝ² => p 0) hz
  apply (eq_div_iff hdx).mpr
  linarith

private lemma det_hit1 {x y z p q a₃ : ℝ²} {u v sL : ℝ}
    (hzp : z = (1 - u) • x + u • p)
    (hzq : z = (1 - v) • q + v • y)
    (ha3 : a₃ = (1 - sL) • x + sL • y) :
    let D (a b h : ℝ²) := (b 0 - a 0) * (h 1 - a 1) - (b 1 - a 1) * (h 0 - a 0)
    u * (1 - v) * D p q a₃ = ((1 - u) * sL + v * (1 - sL)) * D x y z := by
  intro D
  have hp0 : u * p 0 = z 0 - (1 - u) * x 0 := by
    have h := congrArg (fun r : ℝ² => r 0) hzp
    change z 0 = (1 - u) * x 0 + u * p 0 at h; linarith
  have hp1 : u * p 1 = z 1 - (1 - u) * x 1 := by
    have h := congrArg (fun r : ℝ² => r 1) hzp
    change z 1 = (1 - u) * x 1 + u * p 1 at h; linarith
  have hq0 : (1 - v) * q 0 = z 0 - v * y 0 := by
    have h := congrArg (fun r : ℝ² => r 0) hzq
    change z 0 = (1 - v) * q 0 + v * y 0 at h; linarith
  have hq1 : (1 - v) * q 1 = z 1 - v * y 1 := by
    have h := congrArg (fun r : ℝ² => r 1) hzq
    change z 1 = (1 - v) * q 1 + v * y 1 at h; linarith
  have ha0 : a₃ 0 = (1 - sL) * x 0 + sL * y 0 := congrArg (fun r : ℝ² => r 0) ha3
  have ha1 : a₃ 1 = (1 - sL) * x 1 + sL * y 1 := congrArg (fun r : ℝ² => r 1) ha3
  have hrew : u * (1 - v) * D p q a₃ =
      (u * p 0 - u * a₃ 0) * ((1 - v) * q 1 - (1 - v) * a₃ 1) -
      (u * p 1 - u * a₃ 1) * ((1 - v) * q 0 - (1 - v) * a₃ 0) := by
    dsimp [D]; ring
  rw [hrew, hp0, hp1, hq0, hq1, ha0, ha1]
  dsimp [D]
  ring

private lemma det_hit2 {x y z w p q b₃ : ℝ²} {t u v sM : ℝ}
    (hw : w = (1 - t) • x + t • y)
    (hzp : z = (1 - u) • x + u • p)
    (hzq : z = (1 - v) • q + v • y)
    (hb3 : b₃ = (1 - sM) • q + sM • y) :
    let D (a b h : ℝ²) := (b 0 - a 0) * (h 1 - a 1) - (b 1 - a 1) * (h 0 - a 0)
    u * (1 - v) * D w p b₃ = (t * (1 - u) * (1 - sM) - (1 - t) * (sM - v)) * D x y z := by
  intro D
  have hw0 : w 0 = (1 - t) * x 0 + t * y 0 := congrArg (fun r : ℝ² => r 0) hw
  have hw1 : w 1 = (1 - t) * x 1 + t * y 1 := congrArg (fun r : ℝ² => r 1) hw
  have hp0 : u * p 0 = z 0 - (1 - u) * x 0 := by
    have h := congrArg (fun r : ℝ² => r 0) hzp
    change z 0 = (1 - u) * x 0 + u * p 0 at h; linarith
  have hp1 : u * p 1 = z 1 - (1 - u) * x 1 := by
    have h := congrArg (fun r : ℝ² => r 1) hzp
    change z 1 = (1 - u) * x 1 + u * p 1 at h; linarith
  have hq0 : (1 - v) * q 0 = z 0 - v * y 0 := by
    have h := congrArg (fun r : ℝ² => r 0) hzq
    change z 0 = (1 - v) * q 0 + v * y 0 at h; linarith
  have hq1 : (1 - v) * q 1 = z 1 - v * y 1 := by
    have h := congrArg (fun r : ℝ² => r 1) hzq
    change z 1 = (1 - v) * q 1 + v * y 1 at h; linarith
  have hb0 : (1 - v) * b₃ 0 = (1 - sM) * (z 0 - v * y 0) + (1 - v) * sM * y 0 := by
    have h := congrArg (fun r : ℝ² => r 0) hb3
    change b₃ 0 = (1 - sM) * q 0 + sM * y 0 at h
    linear_combination (1 - v) * h + (1 - sM) * hq0
  have hb1 : (1 - v) * b₃ 1 = (1 - sM) * (z 1 - v * y 1) + (1 - v) * sM * y 1 := by
    have h := congrArg (fun r : ℝ² => r 1) hb3
    change b₃ 1 = (1 - sM) * q 1 + sM * y 1 at h
    linear_combination (1 - v) * h + (1 - sM) * hq1
  have hrew : u * (1 - v) * D w p b₃ =
      (u * p 0 - u * w 0) * ((1 - v) * b₃ 1 - (1 - v) * w 1) -
      (u * p 1 - u * w 1) * ((1 - v) * b₃ 0 - (1 - v) * w 0) := by
    dsimp [D]; ring
  rw [hrew, hp0, hp1, hb0, hb1, hw0, hw1]
  dsimp [D]
  ring

private lemma det_hit3 {x y z w p q c₃ : ℝ²} {t u v sN : ℝ}
    (hw : w = (1 - t) • x + t • y)
    (hzp : z = (1 - u) • x + u • p)
    (hzq : z = (1 - v) • q + v • y)
    (hc3 : c₃ = (1 - sN) • x + sN • p) :
    let D (a b h : ℝ²) := (b 0 - a 0) * (h 1 - a 1) - (b 1 - a 1) * (h 0 - a 0)
    u * (1 - v) * D q w c₃ = (v * (1 - t) * sN - t * (u - sN)) * D x y z := by
  intro D
  have hw0 : w 0 = (1 - t) * x 0 + t * y 0 := congrArg (fun r : ℝ² => r 0) hw
  have hw1 : w 1 = (1 - t) * x 1 + t * y 1 := congrArg (fun r : ℝ² => r 1) hw
  have hp0 : u * p 0 = z 0 - (1 - u) * x 0 := by
    have h := congrArg (fun r : ℝ² => r 0) hzp
    change z 0 = (1 - u) * x 0 + u * p 0 at h; linarith
  have hp1 : u * p 1 = z 1 - (1 - u) * x 1 := by
    have h := congrArg (fun r : ℝ² => r 1) hzp
    change z 1 = (1 - u) * x 1 + u * p 1 at h; linarith
  have hq0 : (1 - v) * q 0 = z 0 - v * y 0 := by
    have h := congrArg (fun r : ℝ² => r 0) hzq
    change z 0 = (1 - v) * q 0 + v * y 0 at h; linarith
  have hq1 : (1 - v) * q 1 = z 1 - v * y 1 := by
    have h := congrArg (fun r : ℝ² => r 1) hzq
    change z 1 = (1 - v) * q 1 + v * y 1 at h; linarith
  have hc0 : u * c₃ 0 = u * (1 - sN) * x 0 + sN * (z 0 - (1 - u) * x 0) := by
    have h := congrArg (fun r : ℝ² => r 0) hc3
    change c₃ 0 = (1 - sN) * x 0 + sN * p 0 at h
    linear_combination u * h + sN * hp0
  have hc1 : u * c₃ 1 = u * (1 - sN) * x 1 + sN * (z 1 - (1 - u) * x 1) := by
    have h := congrArg (fun r : ℝ² => r 1) hc3
    change c₃ 1 = (1 - sN) * x 1 + sN * p 1 at h
    linear_combination u * h + sN * hp1
  have hrew : u * (1 - v) * D q w c₃ =
      (u * c₃ 0 - u * w 0) * ((1 - v) * q 1 - (1 - v) * w 1) -
      (u * c₃ 1 - u * w 1) * ((1 - v) * q 0 - (1 - v) * w 0) := by
    dsimp [D]; ring
  rw [hrew, hc0, hc1, hq0, hq1, hw0, hw1]
  dsimp [D]
  ring

private lemma orbit_no_double_hit (X crL crM crN : ℝ)
    (h1 : Prop) (h2 : Prop) (h3 : Prop)
    [Decidable h1] [Decidable h2] [Decidable h3]
    (e1 : h1 → crL = -X)
    (e2 : h2 → (1 + X) * crM = 1)
    (e3 : h3 → X * crN = 1 + X)
    (hcls : (crL < 0 ∧ crM < 0 ∧ crN < 0) ∨
            ((0 < crL ∧ crL < 1) ∧ (0 < crM ∧ crM < 1) ∧ (0 < crN ∧ crN < 1)) ∨
            (1 < crL ∧ 1 < crM ∧ 1 < crN)) :
    (if h1 then 1 else 0) + (if h2 then 1 else 0) + (if h3 then 1 else 0) ≤ 1 := by
  have no12 : ¬ (h1 ∧ h2) := by
    rintro ⟨p1, p2⟩
    have q1 := e1 p1; have q2 := e2 p2
    rcases hcls with ⟨cL, cM, _⟩ | ⟨⟨cL0, cL1⟩, ⟨cM0, cM1⟩, _⟩ | ⟨cL, cM, _⟩
    · nlinarith
    · nlinarith
    · nlinarith
  have no13 : ¬ (h1 ∧ h3) := by
    rintro ⟨p1, p3⟩
    have q1 := e1 p1; have q3 := e3 p3
    rcases hcls with ⟨cL, _, cN⟩ | ⟨⟨cL0, cL1⟩, _, ⟨cN0, cN1⟩⟩ | ⟨cL, _, cN⟩
    · nlinarith
    · nlinarith
    · nlinarith
  have no23 : ¬ (h2 ∧ h3) := by
    rintro ⟨p2, p3⟩
    have q2 := e2 p2; have q3 := e3 p3
    rcases hcls with ⟨_, cM, cN⟩ | ⟨_, ⟨cM0, cM1⟩, ⟨cN0, cN1⟩⟩ | ⟨_, cM, cN⟩
    · nlinarith
    · nlinarith
    · nlinarith
  by_cases p1 : h1 <;> by_cases p2 : h2 <;> by_cases p3 : h3
  · exfalso; exact no12 ⟨p1, p2⟩
  · exfalso; exact no12 ⟨p1, p2⟩
  · exfalso; exact no13 ⟨p1, p3⟩
  · simp [p1, p2, p3]
  · exfalso; exact no23 ⟨p2, p3⟩
  · simp [p1, p2, p3]
  · simp [p1, p2, p3]
  · simp [p1, p2, p3]

end OMA.ProjectiveOrderTransversals

open EuclideanGeometry Finset in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R3.H1 := by
  intro S V _ hVS hdisj A P hA
  let tau2 : AffineSubspace ℝ ℝ² → ℝ := fun L => (P L 2 0 - P L 0 0) / (P L 1 0 - P L 0 0)
  let tau3 : AffineSubspace ℝ ℝ² → ℝ := fun L => (P L 3 0 - P L 0 0) / (P L 1 0 - P L 0 0)
  let cr : AffineSubspace ℝ ℝ² → ℝ := fun L =>
    (tau2 L * (1 - tau3 L)) / ((1 - tau2 L) * tau3 L)
  have hline_props (L : AffineSubspace ℝ ℝ²) (hLA : L ∈ A) :
      P L 0 0 ≠ P L 1 0 ∧ tau2 L ≠ 0 ∧ 1 - tau2 L ≠ 0 ∧ tau3 L ≠ 0 ∧ 1 - tau3 L ≠ 0 ∧
      cr L ≠ 0 ∧ cr L ≠ 1 ∧ P L 3 = (1 - tau3 L) • P L 0 + tau3 L • P L 1 := by
    obtain ⟨_, hPV, hobl⟩ := hA L hLA
    have hne_pt (i j : Fin 4) (hij : i ≠ j) : P L i ≠ P L j := by
      intro hEq
      exact Finset.disjoint_left.mp (hdisj i j hij) (hPV i).1 (hEq ▸ (hPV j).1)
    have hne0 (i j : Fin 4) (hij : i ≠ j) : P L i 0 ≠ P L j 0 :=
      (hobl (P L i) (hVS i (hPV i).1) (P L j) (hVS j (hPV j).1)
        (hPV i).2.1 (hPV j).2.1 (hne_pt i j hij)).1
    have h01 : P L 0 0 ≠ P L 1 0 := hne0 0 1 (by decide)
    have hd01 : P L 1 0 - P L 0 0 ≠ 0 := sub_ne_zero.mpr h01.symm
    have ht2_ne0 : tau2 L ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr (hne0 2 0 (by decide))) hd01
    have h1t2_eq : 1 - tau2 L = (P L 1 0 - P L 2 0) / (P L 1 0 - P L 0 0) := by
      dsimp [tau2]; field_simp [hd01]; ring
    have h1t2_ne0 : 1 - tau2 L ≠ 0 := by
      rw [h1t2_eq]; exact div_ne_zero (sub_ne_zero.mpr (hne0 1 2 (by decide))) hd01
    have ht3_ne0 : tau3 L ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr (hne0 3 0 (by decide))) hd01
    have h1t3_eq : 1 - tau3 L = (P L 1 0 - P L 3 0) / (P L 1 0 - P L 0 0) := by
      dsimp [tau3]; field_simp [hd01]; ring
    have h1t3_ne0 : 1 - tau3 L ≠ 0 := by
      rw [h1t3_eq]; exact div_ne_zero (sub_ne_zero.mpr (hne0 1 3 (by decide))) hd01
    have hcr_ne0 : cr L ≠ 0 :=
      div_ne_zero (mul_ne_zero ht2_ne0 h1t3_ne0) (mul_ne_zero h1t2_ne0 ht3_ne0)
    have hcr_ne1 : cr L ≠ 1 := by
      intro h1
      have hdiff : tau2 L * (1 - tau3 L) = (1 - tau2 L) * tau3 L :=
        (div_eq_one_iff_eq (mul_ne_zero h1t2_ne0 ht3_ne0)).mp h1
      have heq23 : tau2 L = tau3 L := by linarith
      have hp23 : P L 2 0 - P L 0 0 = P L 3 0 - P L 0 0 :=
        (div_left_inj' hd01).mp heq23
      exact hne0 2 3 (by decide) (by linarith)
    have hL_eq : line[ℝ, P L 0, P L 1] = L := by
      obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := (hA L hLA).1
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne (hPV 0).2.1 (hPV 1).2.1 (hne_pt 0 1 (by decide))
    have hP3_mem : P L 3 ∈ line[ℝ, P L 0, P L 1] := hL_eq.symm ▸ (hPV 3).2.1
    exact ⟨h01, ht2_ne0, h1t2_ne0, ht3_ne0, h1t3_ne0, hcr_ne0, hcr_ne1,
      OMA.ProjectiveOrderTransversals.barycentric_of_mem_line h01 hP3_mem⟩
  let B0 := A.filter (fun L => cr L < 0)
  let B1 := A.filter (fun L => 0 ≤ cr L ∧ cr L < 1)
  let B2 := A.filter (fun L => 1 ≤ cr L)
  have hcov : A ⊆ B0 ∪ B1 ∪ B2 := by
    intro L hLA
    rcases lt_or_ge (cr L) 0 with h0 | h0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hLA, h0⟩))
    · rcases lt_or_ge (cr L) 1 with h1 | h1
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hLA, h0, h1⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hLA, h1⟩)
  have hsum_card : A.card ≤ B0.card + B1.card + B2.card :=
    (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le B0 B1) B2.card))
  have check_class (B : Finset (AffineSubspace ℝ ℝ²)) (hBA : B ⊆ A)
      (hcls_B : (∀ L ∈ B, cr L < 0) ∨ (∀ L ∈ B, 0 < cr L ∧ cr L < 1) ∨ (∀ L ∈ B, 1 < cr L)) :
      ∀ L ∈ B, ∀ M ∈ B, ∀ N ∈ B,
        let x := P L 0; let y := P L 1; let w := P L 2
        let q := P M 0; let z := P M 2; let p := P N 1
        P M 1 = y → P N 0 = x → P N 2 = z →
        ∀ t u v : ℝ, w = (1 - t) • x + t • y → z = (1 - u) • x + u • p → z = (1 - v) • q + v • y →
        let D (a b h : ℝ²) := (b 0 - a 0) * (h 1 - a 1) - (b 1 - a 1) * (h 0 - a 0)
        let m : ℕ := if D x y z = 0 then 0 else (if D p q (P L 3) = 0 then 1 else 0) +
          (if D w p (P M 3) = 0 then 1 else 0) + (if D q w (P N 3) = 0 then 1 else 0)
        m ≤ 1 := by
    intro L hLB M hMB N hNB
    dsimp only
    intro hMy hNx hNz t u v htw hup hvq
    let D (a b h : ℝ²) := (b 0 - a 0) * (h 1 - a 1) - (b 1 - a 1) * (h 0 - a 0)
    change (if D (P L 0) (P L 1) (P M 2) = 0 then 0 else
      (if D (P N 1) (P M 0) (P L 3) = 0 then 1 else 0) +
      (if D (P L 2) (P N 1) (P M 3) = 0 then 1 else 0) +
      (if D (P M 0) (P L 2) (P N 3) = 0 then 1 else 0)) ≤ 1
    by_cases hD0 : D (P L 0) (P L 1) (P M 2) = 0
    · simp [hD0]
    · rw [if_neg hD0]
      obtain ⟨hL01, ht2L, h1t2L, hsL0, h1sL0, _, _, hP3L⟩ := hline_props L (hBA hLB)
      obtain ⟨hM01, ht2M, h1t2M, hsM0, h1sM0, _, _, hP3M⟩ := hline_props M (hBA hMB)
      obtain ⟨hN01, ht2N, h1t2N, hsN0, h1sN0, _, _, hP3N⟩ := hline_props N (hBA hNB)
      have ht_eq : t = tau2 L := OMA.ProjectiveOrderTransversals.param_unique hL01 htw
      have hu_eq : u = tau2 N := by
        have hup' : P N 2 = (1 - u) • P N 0 + u • P N 1 := by rw [hNx, hNz]; exact hup
        exact OMA.ProjectiveOrderTransversals.param_unique hN01 hup'
      have hv_eq : v = tau2 M := by
        have hvq' : P M 2 = (1 - v) • P M 0 + v • P M 1 := by rw [hMy]; exact hvq
        exact OMA.ProjectiveOrderTransversals.param_unique hM01 hvq'
      let X : ℝ := (t * (1 - u)) / ((1 - t) * v)
      have ht0 : t ≠ 0 := ht_eq ▸ ht2L
      have h1t0 : 1 - t ≠ 0 := ht_eq ▸ h1t2L
      have hu0 : u ≠ 0 := hu_eq ▸ ht2N
      have h1u0 : 1 - u ≠ 0 := hu_eq ▸ h1t2N
      have hv0 : v ≠ 0 := hv_eq ▸ ht2M
      have h1v0 : 1 - v ≠ 0 := hv_eq ▸ h1t2M
      have e1 : D (P N 1) (P M 0) (P L 3) = 0 → cr L = -X := by
        intro hh1
        have hid := OMA.ProjectiveOrderTransversals.det_hit1 hup hvq hP3L
        change u * (1 - v) * D (P N 1) (P M 0) (P L 3) =
          ((1 - u) * tau3 L + v * (1 - tau3 L)) * D (P L 0) (P L 1) (P M 2) at hid
        rw [hh1, mul_zero] at hid
        have hlin : (1 - u) * tau3 L + v * (1 - tau3 L) = 0 :=
          (mul_eq_zero.mp hid.symm).resolve_right hD0
        change (tau2 L * (1 - tau3 L)) / ((1 - tau2 L) * tau3 L) =
          -((t * (1 - u)) / ((1 - t) * v))
        rw [← ht_eq, ← neg_div, div_eq_div_iff (mul_ne_zero h1t0 hsL0) (mul_ne_zero h1t0 hv0)]
        linear_combination (1 - t) * t * hlin
      have e2 : D (P L 2) (P N 1) (P M 3) = 0 → (1 + X) * cr M = 1 := by
        intro hh2
        have hP3M' : P M 3 = (1 - tau3 M) • P M 0 + tau3 M • P L 1 := by rw [← hMy]; exact hP3M
        have hid := OMA.ProjectiveOrderTransversals.det_hit2 htw hup hvq hP3M'
        change u * (1 - v) * D (P L 2) (P N 1) (P M 3) =
          (t * (1 - u) * (1 - tau3 M) - (1 - t) * (tau3 M - v)) * D (P L 0) (P L 1) (P M 2) at hid
        rw [hh2, mul_zero] at hid
        have hlin : t * (1 - u) * (1 - tau3 M) - (1 - t) * (tau3 M - v) = 0 :=
          (mul_eq_zero.mp hid.symm).resolve_right hD0
        change (1 + (t * (1 - u)) / ((1 - t) * v)) *
          ((tau2 M * (1 - tau3 M)) / ((1 - tau2 M) * tau3 M)) = 1
        rw [← hv_eq, one_add_div (mul_ne_zero h1t0 hv0), div_mul_div_comm,
          div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero h1t0 hv0) (mul_ne_zero h1v0 hsM0))]
        linear_combination v * hlin
      have e3 : D (P M 0) (P L 2) (P N 3) = 0 → X * cr N = 1 + X := by
        intro hh3
        have hP3N' : P N 3 = (1 - tau3 N) • P L 0 + tau3 N • P N 1 := by rw [← hNx]; exact hP3N
        have hid := OMA.ProjectiveOrderTransversals.det_hit3 htw hup hvq hP3N'
        change u * (1 - v) * D (P M 0) (P L 2) (P N 3) =
          (v * (1 - t) * tau3 N - t * (u - tau3 N)) * D (P L 0) (P L 1) (P M 2) at hid
        rw [hh3, mul_zero] at hid
        have hlin : v * (1 - t) * tau3 N - t * (u - tau3 N) = 0 :=
          (mul_eq_zero.mp hid.symm).resolve_right hD0
        change ((t * (1 - u)) / ((1 - t) * v)) *
          ((tau2 N * (1 - tau3 N)) / ((1 - tau2 N) * tau3 N)) =
          1 + (t * (1 - u)) / ((1 - t) * v)
        rw [← hu_eq, div_mul_div_comm, one_add_div (mul_ne_zero h1t0 hv0),
          div_eq_div_iff (mul_ne_zero (mul_ne_zero h1t0 hv0) (mul_ne_zero h1u0 hsN0))
            (mul_ne_zero h1t0 hv0)]
        linear_combination -(1 - t) * v * (1 - u) * hlin
      have hcls3 : (cr L < 0 ∧ cr M < 0 ∧ cr N < 0) ∨
          ((0 < cr L ∧ cr L < 1) ∧ (0 < cr M ∧ cr M < 1) ∧ (0 < cr N ∧ cr N < 1)) ∨
          (1 < cr L ∧ 1 < cr M ∧ 1 < cr N) := by
        rcases hcls_B with h0 | h1 | h2
        · exact Or.inl ⟨h0 L hLB, h0 M hMB, h0 N hNB⟩
        · exact Or.inr (Or.inl ⟨h1 L hLB, h1 M hMB, h1 N hNB⟩)
        · exact Or.inr (Or.inr ⟨h2 L hLB, h2 M hMB, h2 N hNB⟩)
      exact OMA.ProjectiveOrderTransversals.orbit_no_double_hit X (cr L) (cr M) (cr N)
        (D (P N 1) (P M 0) (P L 3) = 0)
        (D (P L 2) (P N 1) (P M 3) = 0)
        (D (P M 0) (P L 2) (P N 3) = 0)
        e1 e2 e3 hcls3
  by_cases h0max : B1.card ≤ B0.card ∧ B2.card ≤ B0.card
  · refine ⟨B0, Finset.filter_subset _ A, by omega, check_class B0 (Finset.filter_subset _ A) ?_⟩
    exact Or.inl fun L hL => (Finset.mem_filter.mp hL).2
  · by_cases h1max : B2.card ≤ B1.card
    · refine ⟨B1, Finset.filter_subset _ A, by omega, check_class B1 (Finset.filter_subset _ A) ?_⟩
      refine Or.inr (Or.inl fun L hL => ?_)
      obtain ⟨hLA, hge0, hlt1⟩ := Finset.mem_filter.mp hL
      exact ⟨lt_of_le_of_ne hge0 (hline_props L hLA).2.2.2.2.2.1.symm, hlt1⟩
    · refine ⟨B2, Finset.filter_subset _ A, by omega, check_class B2 (Finset.filter_subset _ A) ?_⟩
      refine Or.inr (Or.inr fun L hL => ?_)
      obtain ⟨hLA, hge1⟩ := Finset.mem_filter.mp hL
      exact lt_of_le_of_ne hge1 (hline_props L hLA).2.2.2.2.2.2.1.symm
