import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2
import Mathlib.NumberTheory.LucasLehmer

/-!
For a prime seed p = 1 mod 12, put q = (p+1)/2. Remove the seeds
whose odd children consume the fixed core. Each other odd child has a
single unit of supply, so the number of seeds incident to a positive
rounding cost or a child congruent to 2 modulo 3 is bounded by the
sum of the corresponding two budgets. Outside these exceptions a
composite q is squarefree and has at least two distinct simple children.
All of them are 1 mod 3 and have zero rounding cost after shifting.
The two remaining bounds concern forests ending at Mersenne children
and forests having an odd grandchild.

The proof uses the merged demand, rounding and residue budgets. The
shift support calculation follows R2.H2.R3.H1.R1.H2.R3.H1.R2.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H2_R1

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2 (seed_budget shift_bound)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3 (demand_budget)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 (sigma_power_two_times odd_balance_eq)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3 (shifts_two_mod_three_bound)

private theorem shift_prime_support {c a r g : ℕ} {S : Finset ℕ}
    (hp : ∀ q ∈ S, q.Prime)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p))
    (hr : r ∈ S) (hg : g.Prime) (h2 : g ≠ 2) (hd : g ∣ 1+r) : g ∣ c ∨ g ∈ S := by
  have h := hd.trans (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) hr)
  have h' := dvd_mul_of_dvd_right h (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))
  rw [hbal] at h'
  have ng : ¬ g ∣ 2 := fun d => h2 ((Nat.prime_dvd_prime_iff_eq hg Nat.prime_two).mp d)
  rcases hg.dvd_mul.mp h' with hleft | hright
  · exact Or.inl ((hg.dvd_mul.mp ((hg.dvd_mul.mp hleft).resolve_left ng)).resolve_left
      (fun h => ng (hg.dvd_of_dvd_pow h)))
  · obtain ⟨x,hx,hgx⟩ := (hg.prime.dvd_finsetProd_iff _).mp hright
    exact Or.inr (((Nat.prime_dvd_prime_iff_eq hg (hp x hx)).mp hgx).symm ▸ hx)


private theorem product_valuation (S : Finset ℕ) (hp : ∀ q ∈ S, q.Prime) (p : ℕ) :
    (∏ q ∈ S, q).factorization p = if p∈S then 1 else 0 := by
  rw [Nat.factorization_prod (fun q hq => (hp q hq).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun q hq => by rw [(hp q hq).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S p _

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ m K : ℕ, 0 < m ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => let q := (1+p)/2
        (p ∣ 2^a+1 ∧ p % 12 = 1 ∧ m * 2^(Nat.clog 2 p) < (m+1)*p ∧
          ((1+p).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 p ∧ ¬ q.Prime) ∧
        Squarefree q ∧ 2 ≤ q.primeFactors.card ∧
        (∀ d ∈ q.primeFactors, d ∈ S ∧ d % 3 = 1 ∧
          ((1+d).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 d) ∧
        (∀ d ∈ q.primeFactors, ∃ k : ℕ, k.Prime ∧ 3 ≤ k ∧ 1+d = 2^k))).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ m K : ℕ, 0 < m ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => let q := (1+p)/2
        (p ∣ 2^a+1 ∧ p % 12 = 1 ∧ m * 2^(Nat.clog 2 p) < (m+1)*p ∧
          ((1+p).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 p ∧ ¬ q.Prime) ∧
        Squarefree q ∧ 2 ≤ q.primeFactors.card ∧
        (∀ d ∈ q.primeFactors, d ∈ S ∧ d % 3 = 1 ∧
          ((1+d).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 d) ∧
        (∃ d ∈ q.primeFactors, ∃ v : ℕ, v.Prime ∧ v ≠ 2 ∧ v ∣ 1+d ∧ (v ∣ c ∨ v ∈ S)))).card ≤ K

section

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2.H2 := by
  classical
  intro first second c hc powc
  obtain ⟨m, A, hm, first⟩ := first c hc powc
  obtain ⟨l, B, hl, second⟩ := second c hc powc
  let w (n : ℕ) := (n.primeFactorsList.map (Nat.clog 2)).sum
  have shape (n : ℕ) : w n = (n.primeFactorsList.map (Nat.clog 2)).sum := rfl
  let V := ∏ z ∈ c.primeFactors, (1+z^c.factorization z)
  let F := ∑ d ∈ c.primeFactors, (c.factorization d+1)
  let s := max m l
  refine ⟨s,A+B+F+(w c-w V)+(c.factorization 3+1),lt_of_lt_of_le hm (le_max_left _ _),?_⟩
  intro a S b u ha he card upper hp bal
  have f := first a S ha he card upper hp bal
  have g := second a S ha he card upper hp bal
  have primes : ∀ p ∈ S, p.Prime := fun p h => (hp p h).1
  have outside (p : ℕ) (ps : p ∈ S) : ¬p ∣ c := fun hd =>
    (hp p ps).2 (dvd_mul_of_dvd_right hd (2^a))
  have hV : V ≠ 0 := prod_ne_zero_iff.mpr (fun z _ => by positivity)
  have fact : (2^a+1)*V*(∏ z ∈ S,(1+z)) = 2^(a+1)*c*(∏ z ∈ S,z) := by
    change (∏ z ∈ (2^a*c).primeFactors, (1+z^(2^a*c).factorization z)) *
      (∏ z ∈ S,(1+z)) = 2*(2^a*c)*(∏ z ∈ S,z) at bal
    rw [sigma_power_two_times (by omega : 0<a) hc] at bal
    simpa only [V,pow_succ,mul_comm,mul_left_comm,mul_assoc] using bal
  let cost := S.filter (fun q => Nat.clog 2 q < w (1+q))
  let two := S.filter (fun q => q%3=2)
  have cb : cost.card ≤ w c-w V := (seed_budget shape hc.pos.ne' hV primes fact).2
  have tb : two.card ≤ c.factorization 3 + 1 := shifts_two_mod_three_bound hc.pos.ne' primes
    (by simpa only [add_comm] using fact)
  let shift (p : ℕ) := ordCompl[2] (1+p)
  have hnz : ∀ p ∈ S, shift p ≠ 0 := fun p _ => (Nat.ordCompl_pos 2 (by omega : 1+p ≠ 0)).ne'
  have balance : (∏ p ∈ S, shift p) ∣ c * ∏ p ∈ S, p := by
    have e := odd_balance_eq (by omega : 0<a) hc
      (fun p ps => ⟨primes p ps, fun h => (hp p ps).2 (h ▸
        dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) c)⟩) bal
    rw [← e]
    exact dvd_mul_left _ _
  let hit (d : ℕ) := S.filter (fun p => d ∣ shift p)
  have demand (d : ℕ) (dp : d.Prime) : (hit d).card ≤ c.factorization d + (if d∈S then 1 else 0) :=
    demand_budget hc.pos.ne' primes hnz balance dp
  let bad := cost ∪ two
  have bs {d : ℕ} (hd : d ∈ bad) : d ∈ S := by
    rcases mem_union.mp hd with h | h <;> exact (mem_filter.mp h).1
  let coreRoots := c.primeFactors.biUnion hit
  let badRoots := bad.biUnion hit
  have coreBound : coreRoots.card ≤ F := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro d hd
    have hd' := demand d (Nat.prime_of_mem_primeFactors hd)
    split at hd' <;> omega
  have badBound : badRoots.card ≤ bad.card := by
    calc badRoots.card ≤ ∑ d ∈ bad, (hit d).card := card_biUnion_le
         _ ≤ ∑ _ ∈ bad, 1 := sum_le_sum fun d hd => by
           have hd' := demand d (primes d (bs hd))
           simpa [bs hd,Nat.factorization_eq_zero_of_not_dvd (outside d (bs hd))] using hd'
         _ = bad.card := by simp
  let half (p : ℕ) := (1+p)/2
  let good (t p : ℕ) := p ∣ 2^a+1 ∧ p%12=1 ∧ t*2^(Nat.clog 2 p)<(t+1)*p ∧
    w (1+p)=Nat.clog 2 p ∧ ¬ (half p).Prime
  let clean (d : ℕ) := d ∈ S ∧ d%3=1 ∧ w (1+d)=Nat.clog 2 d
  let X := S.filter (fun p => good m p ∧ Squarefree (half p) ∧ 2 ≤ (half p).primeFactors.card ∧
    (∀ d ∈ (half p).primeFactors, clean d) ∧
    ∀ d ∈ (half p).primeFactors, ∃ k : ℕ, k.Prime ∧ 3≤k ∧ 1+d=2^k)
  let Y := S.filter (fun p => good l p ∧ Squarefree (half p) ∧ 2 ≤ (half p).primeFactors.card ∧
    (∀ d ∈ (half p).primeFactors, clean d) ∧
    ∃ d ∈ (half p).primeFactors, ∃ v : ℕ, v.Prime ∧ v≠2 ∧ v ∣ 1+d ∧ (v ∣ c ∨ v ∈ S))
  let D := S.filter (good s)
  change X.card ≤ A at f
  change Y.card ≤ B at g
  change D.card ≤ _
  have cover : D ⊆ (X ∪ Y) ∪ (coreRoots ∪ badRoots) := by
    intro p h
    obtain ⟨ps,hd,h12,hn,hw,comp⟩ := mem_filter.mp h
    by_cases exc : p ∈ coreRoots ∪ badRoots
    · exact mem_union_right _ exc
    apply mem_union_left
    let q := half p
    have splitq : 2*q=1+p := by dsimp [q,half]; omega
    have q3 : q%3=1 := by omega
    have qodd : ¬2∣q := by omega
    have qbig : 1<q := by have := (primes p ps).two_le; omega
    have qshift : q ∣ shift p := Nat.dvd_ordCompl_of_dvd_not_dvd ⟨2,by omega⟩ qodd
    have holds (d : ℕ) (dd : d ∈ q.primeFactors) : clean d := by
      obtain ⟨dp,dq,d0⟩ := Nat.mem_primeFactors.mp dd
      have ph : p ∈ hit d := mem_filter.mpr ⟨ps,dq.trans qshift⟩
      have ndc : ¬d∣c := fun dv => exc (mem_union_left _ (mem_biUnion.mpr
        ⟨d,Nat.mem_primeFactors.mpr ⟨dp,dv,hc.pos.ne'⟩,ph⟩))
      have nd2 : d ≠ 2 := fun eqv => qodd (eqv ▸ dq)
      have ds := (shift_prime_support primes bal ps dp nd2
        (dq.trans ⟨2,by omega⟩)).resolve_left ndc
      have nb : d ∉ bad := fun db => exc (mem_union_right _ (mem_biUnion.mpr ⟨d,db,ph⟩))
      have n2 : d%3≠2 := fun e => nb (mem_union_right _ (mem_filter.mpr ⟨ds,e⟩))
      have n0 : d%3≠0 := fun e => by
        have div := (Nat.dvd_of_mod_eq_zero e).trans dq
        omega
      have free : w (1+d) ≤ Nat.clog 2 d := by
        by_contra! pos
        exact nb (mem_union_left _ (mem_filter.mpr ⟨ds,pos⟩))
      exact ⟨ds,by omega,le_antisymm free (shift_bound shape d)⟩
    have whole := qshift.trans ((dvd_prod_of_mem shift ps).trans balance)
    have sc : Squarefree q := by
      apply Nat.squarefree_of_factorization_le_one (by omega : q ≠ 0)
      intro d
      by_cases dd : d ∈ q.primeFactors
      · have ds := (holds d dd).1
        have pos : (c * ∏ z ∈ S, z) ≠ 0 :=
          mul_ne_zero hc.pos.ne' (prod_ne_zero_iff.mpr (fun z zs => (primes z zs).ne_zero))
        have lim := (Nat.factorization_le_iff_dvd (by omega : q ≠ 0) pos).mpr whole d
        simpa [Nat.factorization_mul hc.pos.ne' (prod_ne_zero_iff.mpr
          (fun z zs => (primes z zs).ne_zero)),Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (outside d ds),product_valuation S primes d,ds] using lim
      · have nz : q.factorization d = 0 := by
          by_contra h
          exact dd (by rwa [← Nat.support_factorization,Finsupp.mem_support_iff])
        omega
    have count : 2 ≤ q.primeFactors.card := by
      obtain ⟨d,dp,dq⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
      have dm := Nat.mem_primeFactors.mpr ⟨dp,dq,(by omega : q ≠ 0)⟩
      by_contra! small
      have pos := card_pos.mpr ⟨d,dm⟩
      obtain ⟨t,ht⟩ := card_eq_one.mp (by omega : q.primeFactors.card = 1)
      have prod := Nat.prod_primeFactors_of_squarefree sc
      have td : t=d := by simpa [ht,eq_comm] using dm
      rw [ht,prod_singleton,td] at prod
      exact comp (show q.Prime from prod ▸ dp)
    have shrink (t : ℕ) (ht : t ≤ s) : good t p := by
      refine ⟨hd,h12,?_,hw,comp⟩
      obtain ⟨d,de⟩ := Nat.exists_eq_add_of_le (Nat.le_pow_clog (by decide : 1<2) p)
      rw [de] at hn ⊢
      nlinarith only [hn,Nat.mul_le_mul_right d ht]
    by_cases leaves : ∀ d ∈ q.primeFactors, ∃ k : ℕ, k.Prime ∧ 3≤k ∧ 1+d=2^k
    · exact mem_union_left _ (mem_filter.mpr ⟨ps,shrink m (le_max_left _ _),sc,count,holds,leaves⟩)
    push Not at leaves
    obtain ⟨d,dd,no⟩ := leaves
    obtain ⟨ds,res,free⟩ := holds d dd
    have dp := primes d ds
    have d3 : 3 < d := by have := dp.two_le; omega
    apply mem_union_right
    refine mem_filter.mpr ⟨ps,shrink l (le_max_right _ _),sc,count,holds,d,dd,?_⟩
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (1+d) with ⟨k,hk⟩ | ⟨v,vp,vd,vo⟩
    · have k3 : 3 ≤ k := by
        by_contra! small
        interval_cases k <;> norm_num at hk <;> omega
      have hm' : mersenne k = d := by dsimp [mersenne]; omega
      exact False.elim (no k ((show (mersenne k).Prime by rwa [hm']).of_mersenne) k3 hk)
    · have v2 : v ≠ 2 := by obtain ⟨i,hi⟩ := vo; omega
      exact ⟨v,vp,v2,vd,shift_prime_support primes bal ds vp v2 vd⟩
  have h := card_le_card cover
  have u1 := card_union_le X Y
  have u2 := card_union_le coreRoots badRoots
  have u3 := card_union_le (X ∪ Y) (coreRoots ∪ badRoots)
  have ub := card_union_le cost two
  change bad.card ≤ cost.card + two.card at ub
  omega

end

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H2_R1
