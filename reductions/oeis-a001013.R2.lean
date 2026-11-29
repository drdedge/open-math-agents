import OMAStatements.S_oeis_a001013
import Mathlib

/-! Cancel the maximal factorial. If at least two integers remain, the last
two contain a prime at least five. Peel its supporting factorial and use the
2-adic bound on the remaining parts. The finite sieve below 1025 is a
separate step. The complementary argument for large indices remains open.

The forward direction is adapted from the merged R1.H1 proof. The maximal
part cancellation and binary digit bounds follow @BillyBlaz's desk notes. -/
namespace OMA.R_oeis_a001013_R2
open OMA.S_oeis_a001013

private theorem structural (k : ℕ) (hk : 3 ≤ k) :
    (IsJordanPolya k → FactorialOfSmaller k) ∧ (FactorialOfSmaller k → ¬ k.Prime) := by
  constructor
  · rintro ⟨s, hs, hprod⟩
    refine ⟨(k - 1) ::ₘ s, ?_, ?_⟩
    · intro j hj
      rw [Multiset.mem_cons] at hj
      rcases hj with rfl | hj
      · omega
      · refine ⟨hs j hj, ?_⟩
        have hdvd : j.factorial ∣ k := by
          rw [← hprod]
          exact Multiset.dvd_prod (Multiset.mem_map_of_mem _ hj)
        have hle : j.factorial ≤ k := Nat.le_of_dvd (by omega) hdvd
        by_contra hjk
        push Not at hjk
        have : k.factorial ≤ j.factorial := Nat.factorial_le hjk
        have : k < k.factorial := Nat.lt_factorial_self hk
        omega
    · rw [Multiset.map_cons, Multiset.prod_cons, hprod]
      have : k = (k - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.factorial_succ]
      rw [← this]; ring
  · rintro ⟨s, hs, hprod⟩ hp
    have hdvd : k ∣ (s.map Nat.factorial).prod := by
      rw [hprod]; exact Nat.dvd_factorial (by omega) le_rfl
    obtain ⟨j, hj, hkx⟩ := hp.prime.exists_mem_multiset_map_dvd hdvd
    have := (Nat.Prime.dvd_factorial hp).1 hkx
    have := (hs j hj).2
    omega

private lemma small {k : ℕ} (hk : 1 ≤ k) (hx : k < 11) (he : k ∉ ({2,9,10} : Set ℕ)) :
    IsJordanPolya k ↔ FactorialOfSmaller k := by
  rcases lt_or_ge k 3 with hl | hl
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at he
    have : k = 1 := by omega
    subst k
    exact ⟨fun _ => ⟨0, by simp, by simp⟩, fun _ => ⟨0, by simp, by simp⟩⟩
  refine ⟨(structural k hl).1, fun hp => ?_⟩
  have hn := (structural k hl).2 hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at he
  interval_cases k <;> first
    | exact False.elim (hn (by decide))
    | exact ⟨{2,2}, by decide, by decide⟩
    | exact ⟨{3}, by decide, by decide⟩
    | exact ⟨{2,2,2}, by decide, by decide⟩
    | omega

private lemma grows {k a b : ℕ} (h : a ≤ b) : k.descFactorial a ∣ k.descFactorial b := by
  induction b, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ b _ ih =>
    rw [Nat.descFactorial_succ]
    exact Dvd.dvd.mul_left ih _

private lemma peel {n : ℕ} {s : Multiset ℕ} (hprod : (s.map Nat.factorial).prod = n)
    {a : ℕ} (ha : a ∈ s) : a.factorial * ((s.erase a).map Nat.factorial).prod = n := by
  rw [← hprod, ← Multiset.cons_erase ha, Multiset.map_cons, Multiset.prod_cons,
    Multiset.erase_cons_head]

private lemma supports {q : ℕ} (hp : q.Prime) (s : Multiset ℕ)
    (hd : q ∣ (s.map Nat.factorial).prod) : ∃ j ∈ s, q ≤ j := by
  obtain ⟨j,hj,hdj⟩ := hp.prime.exists_mem_multiset_map_dvd hd
  exact ⟨j,hj,hp.dvd_factorial.mp hdj⟩

private theorem digits_two_sum_le_log (n : ℕ) (hn : n ≠ 0) :
    (Nat.digits 2 n).sum ≤ Nat.log 2 n + 1 := by
  rw [← Nat.length_digits 2 n (by norm_num) hn]
  have h := List.sum_le_card_nsmul (Nat.digits 2 n) 1 (fun x hx => by
    have := Nat.digits_lt_base (by norm_num : 1 < 2) hx
    omega)
  simpa using h

private theorem two_pow_digits_two_sum_le (n : ℕ) : 2 ^ (Nat.digits 2 n).sum ≤ n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · rw [Nat.digits_def' (by norm_num) h, List.sum_cons, pow_add]
      have ih' := ih (n / 2) (by omega)
      have hr : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hr with hr | hr
      · rw [hr]; simp; omega
      · rw [hr]; simp; omega

private theorem digits_two_sum_le_log_succ (n : ℕ) : (Nat.digits 2 n).sum ≤ Nat.log 2 (n + 1) :=
  Nat.le_log_of_pow_le (by norm_num) (two_pow_digits_two_sum_le n)

private theorem one_le_digits_two_sum {n : ℕ} (hn : n ≠ 0) : 1 ≤ (Nat.digits 2 n).sum := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.digits_def' (by norm_num) (by omega), List.sum_cons]
    have hr : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hr with hr | hr
    · have := ih (n / 2) (by omega) (by omega)
      omega
    · omega

private theorem v2_factorial_eq (n : ℕ) :
    padicValNat 2 n.factorial = n - (Nat.digits 2 n).sum := by
  have h := @sub_one_mul_padicValNat_factorial 2 ⟨Nat.prime_two⟩ n
  simpa using h

private theorem two_adic_bound {a k : ℕ} (hak : a < k) {t : Multiset ℕ}
    (ht : ∀ j ∈ t, 2 ≤ j) (hprod : (t.map Nat.factorial).prod = k.descFactorial (k - a)) :
    ∀ j ∈ t, j ≤ (k - a) + 2 * Nat.log 2 k := by
  intro j hj
  have hj2 := ht j hj
  have hdvd : j.factorial ∣ k.descFactorial (k - a) := by
    rw [← hprod]
    exact Multiset.dvd_prod (Multiset.mem_map_of_mem Nat.factorial hj)
  have hfac : a.factorial * k.descFactorial (k - a) = k.factorial := by
    have := Nat.factorial_mul_descFactorial (show k - a ≤ k by omega)
    rwa [show k - (k - a) = a by omega] at this
  have hP0 : k.descFactorial (k - a) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hfac
    exact Nat.factorial_ne_zero k hfac.symm
  have hjk : j ≤ k := by
    have h1 : j.factorial ∣ k.factorial := by
      rw [← hfac]
      exact Dvd.dvd.mul_left hdvd _
    have h2 : j.factorial ≤ k.factorial := Nat.le_of_dvd (Nat.factorial_pos k) h1
    by_contra hcon
    have := Nat.factorial_lt_of_lt (by omega : 0 < k) (by omega : k < j)
    omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv : padicValNat 2 k.factorial =
      padicValNat 2 a.factorial + padicValNat 2 (k.descFactorial (k - a)) := by
    rw [← hfac]
    exact padicValNat.mul (Nat.factorial_ne_zero a) hP0
  have hvj : padicValNat 2 j.factorial ≤ padicValNat 2 (k.descFactorial (k - a)) := by
    rw [← padicValNat_dvd_iff_le hP0]
    exact dvd_trans pow_padicValNat_dvd hdvd
  rw [v2_factorial_eq, v2_factorial_eq] at hv
  rw [v2_factorial_eq] at hvj
  have hsj := digits_two_sum_le_log j (by omega)
  have hlogj : Nat.log 2 j ≤ Nat.log 2 k := Nat.log_mono_right hjk
  have hsk : 1 ≤ (Nat.digits 2 k).sum := one_le_digits_two_sum (by omega)
  have hsa : (Nat.digits 2 a).sum ≤ Nat.log 2 k :=
    le_trans (digits_two_sum_le_log_succ a) (Nat.log_mono_right (by omega))
  have hsa' : (Nat.digits 2 a).sum ≤ a := Nat.digit_sum_le 2 a
  have hsk' : (Nat.digits 2 k).sum ≤ k := Nat.digit_sum_le 2 k
  omega


private lemma jp_from_quotient {n b : ℕ} (hb : 2 ≤ b) (hd : b.factorial ∣ n)
    (h : IsJordanPolya (n / b.factorial)) : IsJordanPolya n := by
  obtain ⟨s,hs,hprod⟩ := h
  refine ⟨b ::ₘ s,?_,?_⟩
  · intro j hj
    rcases Multiset.mem_cons.mp hj with rfl | hj
    · exact hb
    · exact hs j hj
  · rw [Multiset.map_cons, Multiset.prod_cons, hprod, Nat.mul_div_cancel' hd]

private lemma extract (h : ∀ k : ℕ, 10 ≤ k → ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ k*(k-1)) {k : ℕ} (hk : 11 ≤ k) (hs : FactorialOfSmaller k) :
    IsJordanPolya k ∨ ∃ g p b : ℕ, 2 ≤ g ∧ g < k ∧
    (∀ q : ℕ, q.Prime → q ≤ k → q ≤ k-g) ∧
    p.Prime ∧ 5 ≤ p ∧ p ∣ k.descFactorial g ∧
    (∀ q : ℕ, q.Prime → q ∣ k.descFactorial g → q ≤ p) ∧ p ≤ b ∧ b ≤ k-g ∧ b ≤ g+2*Nat.log 2 k ∧
    b.factorial ∣ k.descFactorial g ∧ IsJordanPolya (k.descFactorial g / b.factorial) := by
  obtain ⟨s, hs, hprod⟩ := hs
  have hne : s ≠ 0 := by
    rintro rfl
    simp only [Multiset.map_zero, Multiset.prod_zero] at hprod
    have := Nat.lt_factorial_self (show 3 ≤ k by omega)
    omega
  obtain ⟨a, ha, hmax⟩ := Multiset.exists_max_image id hne
  have hak := (hs a ha).2
  have ha₂ := (hs a ha).1
  let t := s.erase a
  have ht {j} (hj : j ∈ t) : 2 ≤ j ∧ j ≤ a := by
    have hj' := Multiset.mem_of_mem_erase hj
    exact ⟨(hs j hj').1,hmax j hj'⟩
  have hcut : (t.map Nat.factorial).prod = k.descFactorial (k-a) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos a)
    rw [peel hprod ha]
    have hf := Nat.factorial_mul_descFactorial (Nat.sub_le k a)
    rw [Nat.sub_sub_self hak.le] at hf
    exact hf.symm
  by_cases hnear : k-a=1
  · left
    refine ⟨t, fun j hj => (ht hj).1, ?_⟩
    simpa [hnear] using hcut
  right
  have hlen : 2 ≤ k-a := by omega
  obtain ⟨p₀, hp₀, hp₅, hpair⟩ := h k (by omega)
  have hd₀ : p₀ ∣ k.descFactorial (k-a) := by
    apply dvd_trans _ (grows hlen)
    simpa [Nat.descFactorial_succ, Nat.mul_comm] using hpair
  let m := k.descFactorial (k-a)
  have hm : 0 < m := Nat.descFactorial_pos.mpr (Nat.sub_le _ _)
  let p := Nat.findGreatest (fun q => q.Prime ∧ q ∣ m) m
  have hpmax {q : ℕ} (hq : q.Prime) (hqm : q ∣ m) : q ≤ p :=
    Nat.le_findGreatest (Nat.le_of_dvd hm hqm) ⟨hq,hqm⟩
  have hp5 := hp₅.trans (hpmax hp₀ hd₀)
  have hp' : p.Prime ∧ p ∣ m := Nat.findGreatest_spec (P := fun q => q.Prime ∧ q ∣ m) (Nat.le_of_dvd hm hd₀) ⟨hp₀,hd₀⟩
  obtain ⟨hp,hd⟩ := hp'
  obtain ⟨b, hb, hpb⟩ := supports hp t (hcut.symm ▸ hd)
  have heq := peel hcut hb
  have hdiv : k.descFactorial (k-a) / b.factorial = ((t.erase b).map Nat.factorial).prod := by
    rw [← heq, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]
  have hcover (q : ℕ) (hq : q.Prime) (hqk : q ≤ k) : q ≤ a := by
    obtain ⟨j,hj,hqj⟩ := supports hq s (hprod.symm ▸ hq.dvd_factorial.mpr hqk)
    exact hqj.trans (hmax j hj)
  refine ⟨k-a,p,b,hlen,by omega,?_,hp,hp5,hd,fun _ => hpmax,hpb,?_,?_,⟨_,heq.symm⟩,?_⟩
  · simpa only [Nat.sub_sub_self hak.le] using hcover
  · simpa only [Nat.sub_sub_self hak.le] using (ht hb).2
  · exact two_adic_bound hak (fun j hj => (ht hj).1) hcut b hb
  · exact ⟨t.erase b, fun j hj => (ht (Multiset.mem_of_mem_erase hj)).1,hdiv.symm⟩

def H1 : Prop := ∀ k : ℕ, 10 ≤ k → ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ k * (k-1)

def H2 : Prop := ∀ k g : ℕ, 11 ≤ k → k ≤ 1024 → 2 ≤ g → g < k →
    (∀ q : ℕ, q.Prime → q ≤ k → q ≤ k-g) →
    IsJordanPolya (k.descFactorial g) → IsJordanPolya k

def H3 : Prop := ∀ k g p b : ℕ, 1025 ≤ k → 2 ≤ g → g < k →
    (∀ q : ℕ, q.Prime → q ≤ k → q ≤ k-g) →
    p.Prime → 5 ≤ p → p ∣ k.descFactorial g →
    (∀ q : ℕ, q.Prime → q ∣ k.descFactorial g → q ≤ p) → p ≤ b → b ≤ k-g → b ≤ g + 2*Nat.log 2 k →
    b.factorial ∣ k.descFactorial g →
    IsJordanPolya (k.descFactorial g / b.factorial) → IsJordanPolya k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a001013.main := by
  intro h₁ h₂ h₃ k hk he
  by_cases hs : k < 11
  · exact small hk hs he
  refine ⟨(structural k (by omega)).1, fun h => ?_⟩
  rcases extract h₁ (by omega) h with h | ⟨g,p,b,hg,hl,hgap,hp,hp5,hd,hmax,hb,hub,h₂ad,hf,hjp⟩
  · exact h
  · by_cases hu : k ≤ 1024
    · exact h₂ k g (by omega) hu hg hl hgap (jp_from_quotient (by omega) hf hjp)
    · exact h₃ k g p b (by omega) hg hl hgap hp hp5 hd hmax hb hub h₂ad hf hjp

end OMA.R_oeis_a001013_R2
