import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R1

/-!
# Relative Roth numbers on compressed prime residue classes

Divide each residue class by p and take its relative Roth number. An affine
copy of a cyclic three-free mask glues independent sets from distinct classes.
Anchoring a maximal mask through r or missing r gives two explicit linear
bounds in the fiber weights. Both hold for every r without searching for a
good translate or dilation. H1 is proved as compressed_gluing.

For p² ≤ N the compressed sets lie in [0, N/p]. H2 asks for the original
cubic estimate only when both numerical bounds fall short for every such
prime and residue. These tests use the shorter sets and the cyclic extremal
number, and do not need the original relative Roth number.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ (A : Finset ℕ) (p : ℕ) [Fact p.Prime] (P : Finset (ZMod p)),
    ThreeAPFree (P : Set (ZMod p)) → ∀ r v : ZMod p, v ≠ 0 →
      (∑ i ∈ P, addRothNumber
        ((A.filter (fun x : ℕ => (x : ZMod p) = r + v*i)).image (fun x => x/p))) ≤
        addRothNumber A

def H2 : Prop := ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N*(A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    N*A.card < ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 →
    (rothNumberNat N)^2 < N*A.card →
    (∀ (p : ℕ) [Fact p.Prime], p*p ≤ N → ∀ r : ZMod p,
      let w := fun t : ZMod p =>
        addRothNumber ((A.filter (fun x : ℕ => (x : ZMod p) = t)).image (fun x => x/p))
      let d := addRothNumber (univ : Finset (ZMod p))
      let away := ∑ t ∈ univ.erase r, w t
      K*N*(max ((p-1)*w r + (d-1)*away) (d*away))^2 < A.card^3*(p-1)^2) →
    A.card^3 ≤ K*N*(addRothNumber A)^2

lemma quotientFiber_roth_le (A : Finset ℕ) (p : ℕ) [Fact p.Prime] (r : ZMod p) :
    addRothNumber ((A.filter (fun x : ℕ => (x : ZMod p) = r)).image (fun x => x / p)) ≤
      addRothNumber (A.filter (fun x : ℕ => (x : ZMod p) = r)) := by
  classical
  let F := A.filter (fun x : ℕ => (x : ZMod p) = r)
  let uncompress := fun q : ℕ => r.val + p * q
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hinj : Function.Injective uncompress := by
    intro a b h
    exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h)
  have hinverse (x : ℕ) (hx : x ∈ F) : uncompress (x / p) = x := by
    have hr : (x : ZMod p) = r := (Finset.mem_filter.mp hx).2
    have hm : x % p = r.val := by simpa only [ZMod.val_natCast] using congrArg ZMod.val hr
    change r.val + p * (x / p) = x
    rw [← hm, Nat.mod_add_div]
  obtain ⟨T, hT, hcard, hfree⟩ := addRothNumber_spec (F.image (fun x => x / p))
  have hsub : T.image uncompress ⊆ F := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hT hq)
    rwa [hinverse x hx]
  have hfree' : ThreeAPFree ((T.image uncompress : Finset ℕ) : Set ℕ) := by
    intro x hx y hy z hz hxyz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    apply congrArg uncompress
    apply hfree ha hb hc
    apply Nat.eq_of_mul_eq_mul_left hp
    simp only [Nat.mul_add]
    change (r.val + p * a) + (r.val + p * c) = (r.val + p * b) + (r.val + p * b) at hxyz
    omega
  have hle := hfree'.le_addRothNumber hsub
  rw [Finset.card_image_of_injective _ hinj, hcard] at hle
  exact hle

lemma quotientFiber_le_div (A : Finset ℕ) (p : ℕ) [Fact p.Prime] (r : ZMod p) (N : ℕ)
    (hA : A ⊆ Finset.Icc 1 N) {q : ℕ}
    (hq : q ∈ (A.filter (fun x : ℕ => (x : ZMod p) = r)).image (fun x => x / p)) :
    q ≤ N / p := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  exact Nat.div_le_div_right (Finset.mem_Icc.mp (hA (Finset.mem_filter.mp hx).1)).2

/-- Glue independent subsets from distinct residue classes of a cyclic three-free set. -/
theorem glue {p : ℕ} [Fact p.Prime] (A : Finset ℕ) (D : Finset (ZMod p))
    (freeD : ThreeAPFree (D : Set (ZMod p))) (r v : ZMod p) (hv : v ≠ 0) :
    (∑ i ∈ D, addRothNumber (A.filter (fun x : ℕ => (x : ZMod p) = r+v*i))) ≤
      addRothNumber A := by
  classical
  let fiber (i : ZMod p) := A.filter (fun x : ℕ => (x : ZMod p) = r+v*i)
  choose S sub size free using fun i => addRothNumber_spec (fiber i)
  let U := D.biUnion S
  have inside {i : ZMod p} {x : ℕ} (hx : x ∈ S i) : x ∈ A ∧ (x : ZMod p) = r+v*i :=
    mem_filter.mp (sub i hx)
  have injective : Function.Injective (fun i : ZMod p => r+v*i) := by
    intro i j h
    exact mul_left_cancel₀ hv (add_left_cancel h)
  have disjoint : (D : Set (ZMod p)).PairwiseDisjoint S := by
    intro i hi j hj unequal
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact unequal (injective ((inside hx).2.symm.trans (inside hy).2))
  have union_sub : U ⊆ A := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (inside hi).1
  have union_free : ThreeAPFree (U : Set ℕ) := by
    intro x hx y hy z hz equation
    obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
    obtain ⟨j,hj,hyj⟩ := mem_biUnion.mp hy
    obtain ⟨k,hk,hzk⟩ := mem_biUnion.mp hz
    have modEq : (x : ZMod p) + (z : ZMod p) = (y : ZMod p) + (y : ZMod p) := by simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n : ZMod p)) equation
    rw [(inside hxi).2,(inside hzk).2,(inside hyj).2] at modEq
    have projected : i+k=j+j := by
      apply mul_left_cancel₀ hv
      linear_combination modEq
    have ij := freeD hi hj hk projected
    have kj := freeD hk hj hi (by simpa [add_comm] using projected)
    subst i
    subst k
    exact free j hxi hyj hzk equation
  calc
    _ = ∑ i ∈ D, (S i).card := by apply sum_congr rfl; intro i hi; exact (size i).symm
    _ = U.card := (Finset.card_biUnion disjoint).symm
    _ ≤ _ := union_free.le_addRothNumber union_sub

theorem compressed_gluing : H1 := by
  classical
  intro A p hp P freeP r v hv
  exact (sum_le_sum (fun i _ => quotientFiber_roth_le A p (r+v*i))).trans
    (glue A P freeP r v hv)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R1.H2 := by
  classical
  intro compressed residual
  obtain ⟨K,small⟩ := residual
  refine ⟨K,?_⟩
  intro N A hN sub free nonconc triples sumset roth
  by_contra! failed
  apply (Nat.not_lt_of_ge (small N A hN sub free nonconc triples sumset roth ?_)) failed
  intro p hp smallPrime r
  have pos : 0 < p-1 := by have := (Fact.out : p.Prime).two_le; omega
  have pencil_bound (P : Finset (ZMod p)) (freeP : ThreeAPFree (P : Set (ZMod p))):
      let w := fun t : ZMod p =>
        addRothNumber ((A.filter (fun x : ℕ => (x : ZMod p) = t)).image (fun x => x/p))
      (p-1)*(if 0 ∈ P then w r else 0) +
        (P.erase 0).card*(∑ t ∈ univ.erase r, w t) ≤ (p-1)*addRothNumber A := by
    let w := fun t : ZMod p =>
      addRothNumber ((A.filter (fun x : ℕ => (x : ZMod p) = t)).image (fun x => x/p))
    let V : Finset (ZMod p) := univ.erase 0
    have countV : V.card=p-1 := by simp [V,ZMod.card]
    have sweep (i : ZMod p) (hi : i≠0) :
        (∑ v ∈ V, w (r+v*i)) = ∑ t ∈ univ.erase r, w t := by
      apply Finset.sum_nbij' (fun v => r+v*i) (fun t => (t-r)/i)
      · intro v hv
        have hne := (Finset.mem_erase.mp hv).1
        simp [hne,hi]
      · intro t ht
        have hne := (Finset.mem_erase.mp ht).1
        simp [V, sub_ne_zero.mpr hne,hi]
      · intro v hv; field_simp; ring
      · intro t ht; field_simp; ring
      · intro v hv; rfl
    have bound (v : ZMod p) (hv : v ∈ V) :
        (if 0∈P then w r else 0) + ∑ i ∈ P.erase 0, w (r+v*i) ≤ addRothNumber A := by
      have g := compressed A p P freeP r v (Finset.mem_erase.mp hv).1
      by_cases h : 0 ∈ P
      · simpa [h] using (Finset.add_sum_erase P (fun i => w (r+v*i)) h).le.trans g
      · simpa [h,Finset.erase_eq_of_notMem h] using g
    have all := Finset.sum_le_sum bound
    change (p-1)*(if 0 ∈ P then w r else 0) + _ ≤ _
    calc
      _ = (∑ _v ∈ V, (if 0∈P then w r else 0)) + ∑ i ∈ P.erase 0, ∑ v ∈ V, w (r+v*i) := by
        simp_rw [Finset.sum_congr rfl (fun i (hi : i ∈ P.erase 0) => sweep i (Finset.mem_erase.mp hi).1)]
        simp [countV,w]
      _ = ∑ v ∈ V, ((if 0∈P then w r else 0) + ∑ i ∈ P.erase 0, w (r+v*i)) := by
        rw [sum_add_distrib, Finset.sum_comm (s := P.erase 0)]
      _ ≤ ∑ _v ∈ V, addRothNumber A := all
      _ = _ := by simp [countV]

  -- Translate an extremal mask through the anchor, then translate it to miss the anchor.
  have masks :
      ∃ P Q : Finset (ZMod p), ThreeAPFree (P : Set (ZMod p)) ∧
        ThreeAPFree (Q : Set (ZMod p)) ∧ 0 ∈ P ∧ 0 ∉ Q ∧
        P.card = addRothNumber (univ : Finset (ZMod p)) ∧ Q.card = P.card := by
    classical
    obtain ⟨D,hD,hcard,free⟩ := addRothNumber_spec (univ : Finset (ZMod p))
    have one : 1 ≤ addRothNumber (univ : Finset (ZMod p)) := by
      have singleton : ThreeAPFree (({0} : Finset (ZMod p)) : Set (ZMod p)) := by
        simpa only [Finset.coe_singleton] using threeAPFree_singleton (0 : ZMod p)
      simpa using singleton.le_addRothNumber
        (show ({0} : Finset (ZMod p)) ⊆ univ by simp)
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < D.card by omega)
    have outside : ∃ b : ZMod p, b ∉ D := by
      by_contra! full
      have eq : (0 : ZMod p) = 1 := free (full 0) (full 1) (full 2) (by ring)
      exact zero_ne_one eq
    obtain ⟨b,hb⟩ := outside
    let shift (j : ZMod p) := D.image (fun x => x-j)
    have shifted (j : ZMod p) : ThreeAPFree (shift j : Set (ZMod p)) := by
      intro x hx y hy z hz eq
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      have mid : s+u=t+t := by linear_combination eq
      rw [free hs ht hu mid]
    have card_shift (j : ZMod p) : (shift j).card = D.card :=
      card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
    refine ⟨shift a,shift b,shifted a,shifted b,mem_image.mpr ⟨a,ha,sub_self a⟩,?_,
      (card_shift a).trans hcard,(card_shift b).trans (card_shift a).symm⟩
    intro h
    obtain ⟨x,hx,eq⟩ := mem_image.mp h
    exact hb (sub_eq_zero.mp eq ▸ hx)
  obtain ⟨P,Q,hP,hQ,zeroP,zeroQ,cardP,cardQ⟩ := masks
  have profile :
    let w := fun t : ZMod p =>
      addRothNumber ((A.filter (fun x : ℕ => (x : ZMod p) = t)).image (fun x => x/p))
    let d := addRothNumber (univ : Finset (ZMod p))
    let away := ∑ t ∈ univ.erase r, w t
    max ((p-1)*w r + (d-1)*away) (d*away) ≤ (p-1)*addRothNumber A := by
    apply max_le
    · simpa [zeroP, Finset.card_erase_of_mem zeroP, cardP] using pencil_bound P hP
    · simpa [zeroQ, Finset.erase_eq_of_notMem zeroQ, cardQ, cardP] using pencil_bound Q hQ
  have scaled := Nat.mul_le_mul_left (K*N) (Nat.pow_le_pow_left profile 2)
  simp only [mul_pow] at scaled
  exact scaled.trans_lt (by
    rw [mul_comm ((p-1)^2) ((addRothNumber A)^2), ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right failed (Nat.pow_pos pos))

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R1_H2_R1
