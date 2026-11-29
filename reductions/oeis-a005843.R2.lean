import OMAStatements.S_oeis_a005843

-- Credit: @drdedge
-- The odd prime-power convolution counts ordered representations of m.
-- For a chosen prime r, a complementary prime power divisible by r
-- must be a pure power of r. This excludes impossible contaminants
-- before comparing the convolution with the possible proper summands.
-- Thanks to @diegopluna for the conditional extremal-prime argument
-- and to @fullstackzach for the verified Desbiaux identities in R1.H1.

open OMA.S_oeis_a005843 Finset
namespace OMA.R_oeis_a005843_R2

private lemma altSum_succ (n : ℕ) :
    altSum (n + 1) = altSum n + (-1 : ℤ) ^ n * (2 * ((n : ℤ) + 1)) := by
  unfold altSum
  rw [Finset.sum_Icc_succ_top (by omega)]
  simp [a]

private lemma altSum_even_odd (m : ℕ) :
    altSum (2 * m) = -(2 * (m : ℤ)) ∧ altSum (2 * m + 1) = 2 * (m : ℤ) + 2 := by
  induction m with
  | zero => simp [altSum, a]
  | succ m ih =>
    have h1 : altSum (2 * (m + 1)) = -(2 * ((m + 1 : ℕ) : ℤ)) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, altSum_succ, ih.2,
        pow_succ, pow_mul]
      push_cast
      ring
    refine ⟨h1, ?_⟩
    rw [altSum_succ, h1, pow_mul]
    push_cast
    ring

private lemma altSum_formula (n : ℕ) :
    altSum n = (-1 : ℤ) ^ (n + 1) * (A052928 (n + 1) : ℤ) ∧
      (A002378 n : ℤ) - 2 * (2 * (A008794 (n + 1) : ℤ)) = -altSum n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h := (altSum_even_odd m).1
    have e1 : (2 * m + 1) / 2 = m := by omega
    simp only [A052928, A002378, A008794, e1, h]
    constructor
    · rw [pow_succ, pow_mul]; push_cast; ring
    · push_cast; ring
  · have h := (altSum_even_odd m).2
    have e1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    simp only [A052928, A002378, A008794, e1, h]
    constructor
    · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]; push_cast; ring
    · push_cast; ring

private theorem odd_of_prime_add {n p q : ℕ} (hn : 2 < n) (hp : p.Prime) (hq : q.Prime)
    (h : p + q = 2 * n) : Odd p := by
  rcases hp.eq_two_or_odd' with rfl | hpo
  · rcases hq.eq_two_or_odd' with rfl | ⟨k, hk⟩ <;> omega
  · exact hpo
private theorem selcoe_of_goldbach
    (n : ℕ) (hn : 2 < n)
    (G : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2*n) :
    ∃ g s : ℕ, IsGreatest (goldbachPrimes n) g ∧ IsLeast (oddGoldbachPrimes n) s ∧
      a n = g + s := by
  obtain ⟨p, q, hp, hq, hpq⟩ := G
  have hne1 : (goldbachPrimes n).Nonempty := ⟨p, hp, q, hq, hpq⟩
  have hne2 : (oddGoldbachPrimes n).Nonempty :=
    ⟨p, hp, odd_of_prime_add hn hp hq hpq, q, hq,
      odd_of_prime_add hn hq hp (by omega), hpq⟩
  have hbdd : BddAbove (goldbachPrimes n) := ⟨2 * n, fun x ⟨_, y, _, hy⟩ => by omega⟩
  have hG : IsGreatest (goldbachPrimes n) (sSup (goldbachPrimes n)) :=
    ⟨Nat.sSup_mem hne1 hbdd, fun x hx => le_csSup hbdd hx⟩
  have hL : IsLeast (oddGoldbachPrimes n) (sInf (oddGoldbachPrimes n)) :=
    ⟨Nat.sInf_mem hne2, fun x hx => Nat.sInf_le hx⟩
  refine ⟨_, _, hG, hL, ?_⟩
  obtain ⟨hgp, qg, hqg, hgq⟩ := hG.1
  obtain ⟨hsp, _, qs, hqs, _, hsq⟩ := hL.1
  have h1 : qs ≤ sSup (goldbachPrimes n) := hG.2 ⟨hqs, _, hsp, by omega⟩
  have h2 : sInf (oddGoldbachPrimes n) ≤ qg :=
    hL.2 ⟨hqg, odd_of_prime_add hn hqg hgp (by omega), _, hgp,
      odd_of_prime_add hn hgp hqg hgq, by omega⟩
  simp only [a]
  omega
/-- Bound the ordered pairs containing a proper power by counting
that summand once on each side, after one prime divisibility test. -/
def H1 : Prop :=
  ∀ m r : ℕ, r.Prime →
    let c := (Icc 2 (m-2)).filter (fun k => Odd k ∧ IsPrimePow k ∧ Odd (m-k) ∧ IsPrimePow (m-k))
    let g := (Icc 2 (m-2)).filter (fun k => k.Prime ∧ (m-k).Prime)
    let b := (Icc 2 (m-2)).filter (fun k => Odd k ∧ IsPrimePow k ∧ ¬k.Prime ∧
      (¬ r ∣ m-k ∨ r^((m-k).factorization r) = m-k))
    c.card ≤ g.card + 2*b.card

/-- Only the even integers where every single-prime count is too small
require separate Goldbach witnesses. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → ¬n.Prime →
    let m := 2*n
    let c := (Icc 2 (m-2)).filter (fun k => Odd k ∧ IsPrimePow k ∧ Odd (m-k) ∧ IsPrimePow (m-k))
    (∀ r : ℕ, r.Prime → r ≤ m →
      let b := (Icc 2 (m-2)).filter (fun k => Odd k ∧ IsPrimePow k ∧ ¬k.Prime ∧
      (¬ r ∣ m-k ∨ r^((m-k).factorization r) = m-k))
      c.card ≤ 2*b.card) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = m


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005843.main := by
  intro count exceptional
  refine ⟨fun n _ => (altSum_formula n).1, fun n _ => (altSum_formula n).2, ?_⟩
  intro n hn
  apply selcoe_of_goldbach n hn
  by_cases hprime : n.Prime
  · exact ⟨n,n,hprime,hprime,by omega⟩
  let m := 2*n
  let c := (Icc 2 (m-2)).filter (fun k => Odd k ∧ IsPrimePow k ∧ Odd (m-k) ∧ IsPrimePow (m-k))
  let b := fun r : ℕ => (Icc 2 (m-2)).filter (fun k => Odd k ∧ IsPrimePow k ∧ ¬k.Prime ∧
      (¬ r ∣ m-k ∨ r^((m-k).factorization r) = m-k))
  let g := (Icc 2 (m-2)).filter (fun k => k.Prime ∧ (m-k).Prime)
  by_cases allSmall : ∀ r : ℕ, r.Prime → r ≤ m → c.card ≤ 2*(b r).card
  · exact exceptional n hn hprime allSmall
  push Not at allSmall
  obtain ⟨r,hr,_,hlarge⟩ := allSmall
  have hbound : c.card ≤ g.card + 2*(b r).card := count m r hr
  have hpos : 0 < g.card := by omega
  obtain ⟨p,hp⟩ := card_pos.mp hpos
  obtain ⟨hint,hp,hq⟩ := mem_filter.mp hp
  have hup := (mem_Icc.mp hint).2
  exact ⟨p,m-p,hp,hq,by change p+(m-p)=m; omega⟩

/-- Independently of which modular filter is used, the total population of
proper prime powers has an explicit square-root times logarithm bound. -/
theorem proper_power_bound (m : ℕ) :
    ((Icc 2 (m-2)).filter (fun k => IsPrimePow k ∧ ¬k.Prime)).card ≤ (m.sqrt - 1) * (Nat.log 2 m - 1) := by
  let grid := Icc 2 m.sqrt ×ˢ Icc 2 (Nat.log 2 m)
  have hs : ((Icc 2 (m-2)).filter (fun k => IsPrimePow k ∧ ¬k.Prime)) ⊆ grid.image (fun z : ℕ × ℕ => z.1 ^ z.2) := by
    intro y hy
    obtain ⟨hmem,hypp,hyn⟩ := mem_filter.mp hy
    obtain ⟨k,hk,hpos,p,_,heq,hp⟩ := (isPrimePow_nat_iff_bounded_log y).mp hypp
    have hk2 : 2 ≤ k := by
      by_contra! h
      have hk1 : k = 1 := by omega
      simp only [hk1,pow_one] at heq
      exact hyn (heq.symm ▸ hp)
    have hym : y ≤ m := (mem_Icc.mp hmem).2.trans (Nat.sub_le _ _)
    have hpm : p ≤ m.sqrt := by
      apply Nat.le_sqrt'.mpr
      calc
        p^2 ≤ p^k := Nat.pow_le_pow_right hp.pos hk2
        _ = y := heq.symm
        _ ≤ m := hym
    refine mem_image.mpr ⟨(p,k), mem_product.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hpm⟩,
      mem_Icc.mpr ⟨hk2,hk.trans (Nat.log_mono_right hym)⟩⟩, heq.symm⟩
  have hc := (card_le_card hs).trans card_image_le
  simpa [grid,card_product,Nat.card_Icc,show ∀ a : ℕ, a+1-2 = a-1 by omega] using hc

set_option maxRecDepth 8192 in
/-- Filtering at three leaves five candidates for the composite coordinate at 328. -/
theorem modulus_three_at_328 :
    let m := 328
    let r := 3
    let c := (Icc 2 (m-2)).filter (fun k => Odd k ∧ IsPrimePow k ∧ Odd (m-k) ∧ IsPrimePow (m-k))
    let b := (Icc 2 (m-2)).filter (fun k => Odd k ∧ IsPrimePow k ∧ ¬k.Prime ∧
      (¬ r ∣ m-k ∨ r^((m-k).factorization r) = m-k))
    c.card = 20 ∧ b.card = 5 := by
  constructor <;> decide +kernel

end OMA.R_oeis_a005843_R2
