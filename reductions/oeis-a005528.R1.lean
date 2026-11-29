import OMAStatements.S_oeis_a005528
open OMA.S_oeis_a005528 Finset Filter
open scoped Topology Classical
-- Credit: @drdedge
-- Distinct large prime divisors of the finite quadratic product count the
-- qualifying indices apart from an error of at most pi(2N). Compare their
-- normalized count to the reciprocal-prime sum between N and N squared.
namespace OMA.R_oeis_a005528_R1

private theorem unique_index {k m p : ℕ} (hp : p.Prime)
    (hk : p ∣ k^2+1) (hm : p ∣ m^2+1) (hk' : 2*k ≤ p) (hm' : 2*m ≤ p) : k = m := by
  have less {i j : ℕ} (hi : p ∣ i^2+1) (hj : p ∣ j^2+1) (hb : 2*j ≤ p) (hij : i < j) : False := by
    have e : j^2+1 = (i^2+1)+(j-i)*(j+i) := by
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hij.le
      rw [hd,Nat.add_sub_cancel_left]
      ring
    have hd := (Nat.dvd_add_right hi).mp (e ▸ hj)
    rcases hp.dvd_mul.mp hd with h | h
    · have := Nat.le_of_dvd (show 0 < j-i by omega) h
      omega
    · have := Nat.le_of_dvd (show 0 < j+i by omega) h
      omega
  rcases lt_trichotomy k m with h|h|h
  · exact (less hk hm hm' h).elim
  · exact h
  · exact (less hm hk hk' h).elim

private theorem unique_prime {k p q : ℕ} (hk : 0 < k) (hp : p.Prime) (hq : q.Prime)
    (hd : p ∣ k^2+1) (he : q ∣ k^2+1) (hp' : 2*k ≤ p) (hq' : 2*k ≤ q) : p = q := by
  by_contra hn
  have hprod := ((Nat.coprime_primes hp hq).mpr hn).mul_dvd_of_dvd_of_dvd hd he
  have hle := Nat.le_of_dvd (show 0 < k^2+1 by positivity) hprod
  have hm := Nat.mul_le_mul hp' hq'
  nlinarith [Nat.mul_le_mul_left k (show 1 ≤ k by omega)]

theorem incidence (N : ℕ) : ((∏ k ∈ range (N+1), (k^2+1)).primeFactors.filter (fun p => 2*N<p)).card ≤ Nat.count IsTerm (N+1) ∧
    Nat.count IsTerm (N+1) ≤ ((∏ k ∈ range (N+1), (k^2+1)).primeFactors.filter (fun p => 2*N<p)).card + Nat.primeCounting (2*N) := by
  classical
  let G := (range (N+1)).filter IsTerm
  let P := ∏ k ∈ range (N+1), (k^2+1)
  let L := P.primeFactors.filter (fun p => 2*N < p)
  let w (k : ℕ) := if h : IsTerm k then h.2.choose else 0
  have ws {k : ℕ} (h : IsTerm k) :
      (w k).Prime ∧ w k ∣ k^2+1 ∧ 2*k ≤ w k := by
    simpa only [w,dif_pos h] using h.2.choose_spec
  have hG : G.card = Nat.count IsTerm (N+1) := (Nat.count_eq_card_filter_range ..).symm
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k _ => by positivity)
  have hI : (G.image w).card = G.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj eq
    have wi := ws (Finset.mem_filter.mp hi).2
    have wj := ws (Finset.mem_filter.mp hj).2
    rw [← eq] at wj
    exact unique_index wi.1 wi.2.1 wj.2.1 wi.2.2 wj.2.2
  have hsub : L ⊆ G.image w := by
    intro p hp
    obtain ⟨hp1,hb⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp,hd,_⟩ := Nat.mem_primeFactors.mp hp1
    obtain ⟨k,hk,hdk⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hd
    have hkN := Finset.mem_range.mp hk
    have hkpos : 0 < k := by
      by_contra! hz
      have heq : k=0 := by omega
      simp [heq,hpp.not_dvd_one] at hdk
    have hterm : IsTerm k := ⟨hkpos,p,hpp,hdk,by omega⟩
    have hw := ws hterm
    exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨hk,hterm⟩,
      unique_prime hkpos hw.1 hpp hw.2.1 hdk hw.2.2 (by omega)⟩
  have hsup : G.image w ⊆ L ∪ (2*N).primesLE := by
    intro p hp
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hr,ht⟩ := Finset.mem_filter.mp hk
    have hw := ws ht
    by_cases hb : 2*N < w k
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨hw.1.mem_primeFactors
        ((Prime.dvd_finsetProd_iff hw.1.prime _).mpr ⟨k,hr,hw.2.1⟩) hP,hb⟩
    · exact Finset.mem_union_right _ (Nat.mem_primesLE.mpr ⟨by omega,hw.1⟩)
  change L.card ≤ _ ∧ _ ≤ L.card + _
  rw [← hG, ← hI, ← Nat.primesLE_card_eq_primeCounting]
  exact ⟨Finset.card_le_card hsub,
    (Finset.card_le_card hsup).trans (Finset.card_union_le ..)⟩

private theorem pc_div_tendsto :
    Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hC := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  have hC' : ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ) ≤ (Real.log 4 + 1) * (n : ℝ) / Real.log (n : ℝ) := by
    have := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually hC
    filter_upwards [this] with n hn
    simpa using hn
  have hlim : Tendsto (fun n : ℕ => (Real.log 4 + 1) / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards with n
    positivity
  · filter_upwards [hC', eventually_ge_atTop 2] with n hn h2
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
      linarith
    rw [div_le_iff₀ hn0]
    have e : (Real.log 4 + 1) / Real.log (n : ℝ) * (n : ℝ)
        = (Real.log 4 + 1) * (n : ℝ) / Real.log (n : ℝ) := by ring
    rw [e]
    exact hn

theorem pc_div : Tendsto (fun n : ℕ => (Nat.primeCounting (2*n) : ℝ)/n) atTop (𝓝 0) := by
  have hscale : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  have h := (pc_div_tendsto.comp hscale).mul_const 2
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change (Nat.primeCounting (2*n) : ℝ) / ((2*n : ℕ) : ℝ) * 2 = _
  push_cast
  field_simp

theorem inverse (h : Tendsto (fun n : ℕ => (Nat.count IsTerm (n+1) : ℝ)/n) atTop (𝓝 (Real.log 2))) :
    type_of% @OMA.S_oeis_a005528.main := by
  classical
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have inf : (Set.ofPred IsTerm).Infinite := by
    intro hf
    have hz : Tendsto (fun n : ℕ => (Nat.count IsTerm (n+1) : ℝ)/n) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
          Tendsto (fun n : ℕ => (hf.toFinset.card : ℝ)/n) atTop (𝓝 0))
      · filter_upwards with n
        positivity
      · filter_upwards with n
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.count_le_card hf (n+1)) (by positivity)
    exact hlog.ne' (tendsto_nhds_unique h hz)
  have ht : Tendsto a atTop atTop :=
    (Nat.nth_strictMono inf).tendsto_atTop.comp (tendsto_sub_atTop_nat 1)
  have hseq := (h.comp ht).inv₀ hlog.ne'
  rw [← one_div] at hseq
  apply hseq.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  change ((Nat.count IsTerm (Nat.nth IsTerm (n-1)+1) : ℝ) / (a n : ℝ))⁻¹ = _
  rw [Nat.count_nth_succ_of_infinite inf, inv_div]
  congr 2
  omega


/-- The annular reciprocal-prime sum, a consequence of Mertens' second theorem. -/
def H1 : Prop := Tendsto (fun N : ℕ => ((∑ p ∈ (Ioc 0 (N^2)).filter Nat.Prime, (1 : ℝ)/p) - (∑ p ∈ (Ioc 0 N).filter Nat.Prime, (1 : ℝ)/p))) atTop (𝓝 (Real.log 2))

/-- Unweighted discrepancy for the large prime factors of the quadratic product. -/
def H2 : Prop := Tendsto (fun N : ℕ => (((∏ k ∈ range (N+1), (k^2+1)).primeFactors.filter (fun p => 2*N<p)).card : ℝ)/N - ((∑ p ∈ (Ioc 0 (N^2)).filter Nat.Prime, (1 : ℝ)/p) - (∑ p ∈ (Ioc 0 N).filter Nat.Prime, (1 : ℝ)/p))) atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005528.main := by
  let B (N : ℕ) := ((∏ k ∈ range (N+1), (k^2+1)).primeFactors.filter (fun p => 2*N<p)).card
  let E (N : ℕ) := ((∑ p ∈ (Ioc 0 (N^2)).filter Nat.Prime, (1 : ℝ)/p) - (∑ p ∈ (Ioc 0 N).filter Nat.Prime, (1 : ℝ)/p))
  intro baseline discrepancy
  change Tendsto E atTop (𝓝 (Real.log 2)) at baseline
  change Tendsto (fun n : ℕ => (B n : ℝ)/n-E n) atTop (𝓝 0) at discrepancy
  apply inverse
  have hb : Tendsto (fun n : ℕ => (B n : ℝ) / n) atTop (𝓝 (Real.log 2)) := by
    simpa only [sub_add_cancel, zero_add] using discrepancy.add baseline
  have hu := hb.add pc_div
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hb hu
  · filter_upwards with n
    exact div_le_div_of_nonneg_right (by exact_mod_cast (incidence n).1) (by positivity)
  · filter_upwards with n
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (incidence n).2) (by positivity)
end OMA.R_oeis_a005528_R1
