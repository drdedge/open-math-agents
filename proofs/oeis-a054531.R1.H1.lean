import OMAReductions.R_oeis_a054531_R1
import Mathlib

namespace OMA_oeis_a054531_R1_H1

open OMA.S_oeis_a054531

private def M (n : ℕ) (f : ℕ → ℕ) : Multiset ℕ :=
  ((Finset.range n).val.map (fun r => r + f r)).filter (0 < ·)

private lemma range_succ_eq (m : ℕ) :
    (Finset.range (m + 1)).val = 0 ::ₘ ((Finset.range m).val.map (· + 1)) := by
  induction m with
  | zero => decide
  | succ k ih =>
    have h1 : (Finset.range (k + 2)).val = (k + 1) ::ₘ (Finset.range (k + 1)).val := by
      rw [Finset.range_add_one, Finset.insert_val_of_notMem (by simp)]
    have h2 : (Finset.range (k + 1)).val = k ::ₘ (Finset.range k).val := by
      rw [Finset.range_add_one, Finset.insert_val_of_notMem (by simp)]
    calc (Finset.range (k + 2)).val
        = (k + 1) ::ₘ (Finset.range (k + 1)).val := h1
      _ = (k + 1) ::ₘ 0 ::ₘ ((Finset.range k).val.map (· + 1)) := by rw [ih]
      _ = 0 ::ₘ (k + 1) ::ₘ ((Finset.range k).val.map (· + 1)) := Multiset.cons_swap _ _ _
      _ = 0 ::ₘ ((k ::ₘ (Finset.range k).val).map (· + 1)) := by rw [Multiset.map_cons]
      _ = 0 ::ₘ ((Finset.range (k + 1)).val.map (· + 1)) := by rw [← h2]

private lemma M_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ r < n, f r = g r) :
    M n f = M n g := by
  unfold M
  congr 1
  refine Multiset.map_congr rfl fun r hr => ?_
  have hr' : r < n := Finset.mem_range.mp hr
  rw [h r hr']

private lemma sum_filter_pos (s : Multiset ℕ) :
    (s.filter (0 < ·)).sum = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : 0 < a
    · simp [ha, ih]
    · have ha0 : a = 0 := by omega
      simp [ha0, ih]

private lemma M_sum (n : ℕ) (f : ℕ → ℕ) :
    (M n f).sum = n * (n - 1) / 2 + ∑ r ∈ Finset.range n, f r := by
  unfold M
  rw [sum_filter_pos]
  change ∑ r ∈ Finset.range n, (r + f r) = _
  rw [Finset.sum_add_distrib, Finset.sum_range_id]

private lemma step_M (m : ℕ) (f : ℕ → ℕ) (hf : ∀ r, f r ≤ 1) (hne : 1 ≤ m ∨ f 0 = 1) :
    step (M (m + 1) f) = M (m + 1) (fun r => f ((r + 1) % (m + 1))) := by
  have hM : M (m + 1) f =
      ((f 0) ::ₘ (Finset.range m).val.map (fun r => r + 1 + f (r + 1))).filter (0 < ·) := by
    unfold M
    rw [range_succ_eq, Multiset.map_cons, Multiset.map_map]
    simp [Function.comp_def]
  have htail_pos :
      (((Finset.range m).val.map (fun r => r + 1 + f (r + 1))).filter (0 < ·)) =
        (Finset.range m).val.map (fun r => r + 1 + f (r + 1)) := by
    rw [Multiset.filter_eq_self]
    intro x hx
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx
    omega
  have hM' : M (m + 1) f =
      (if 0 < f 0 then
        f 0 ::ₘ (Finset.range m).val.map (fun r => r + 1 + f (r + 1))
      else
        (Finset.range m).val.map (fun r => r + 1 + f (r + 1))) := by
    rw [hM]
    by_cases h0 : 0 < f 0
    · rw [Multiset.filter_cons_of_pos _ h0, htail_pos, if_pos h0]
    · rw [Multiset.filter_cons_of_neg _ h0, htail_pos, if_neg h0]
  have hcard : (M (m + 1) f).card = m + f 0 := by
    rw [hM']
    have hf0 := hf 0
    split_ifs with h0
    · have : f 0 = 1 := by omega
      simp [this]
    · have : f 0 = 0 := by omega
      simp [this]
  have hdec : ((M (m + 1) f).map (· - 1)).filter (0 < ·) =
      ((Finset.range m).val.map (fun r => r + f (r + 1))).filter (0 < ·) := by
    rw [hM']
    have hf0 := hf 0
    split_ifs with h0
    · have hf01 : f 0 = 1 := by omega
      rw [Multiset.map_cons, hf01, show 1 - 1 = 0 by rfl,
        Multiset.filter_cons_of_neg _ (by decide), Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun r _ => ?_
      dsimp only [Function.comp_def]; omega
    · rw [Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun r _ => ?_
      dsimp only [Function.comp_def]; omega
  have hrhs : M (m + 1) (fun r => f ((r + 1) % (m + 1))) =
      (m + f 0) ::ₘ (((Finset.range m).val.map (fun r => r + f (r + 1))).filter (0 < ·)) := by
    unfold M
    rw [Finset.range_add_one, Finset.insert_val_of_notMem (by simp), Multiset.map_cons]
    dsimp only
    have hmod_top : (m + 1) % (m + 1) = 0 := Nat.mod_self (m + 1)
    rw [hmod_top]
    have hpos_top : 0 < m + f 0 := by omega
    rw [Multiset.filter_cons_of_pos _ hpos_top]
    congr 2
    refine Multiset.map_congr rfl fun r hr => ?_
    have hr' : r < m := Finset.mem_range.mp hr
    rw [Nat.mod_eq_of_lt (by omega)]
  unfold step
  rw [hcard, hdec, hrhs]

private lemma step_iterate_M (m : ℕ) (f : ℕ → ℕ) (hf : ∀ r, f r ≤ 1)
    (hne : ∀ t, 1 ≤ m ∨ f (t % (m + 1)) = 1) (t : ℕ) :
    step^[t] (M (m + 1) f) = M (m + 1) (fun r => f ((r + t) % (m + 1))) := by
  induction t with
  | zero =>
    simp only [Function.iterate_zero, id_eq, add_zero]
    exact M_congr fun r hr => by rw [Nat.mod_eq_of_lt hr]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    rw [step_M m (fun r => f ((r + t) % (m + 1))) (fun r => hf _) (by
      simpa [zero_add] using hne t)]
    refine M_congr fun r _ => ?_
    have hmod : ((r + 1) % (m + 1) + t) % (m + 1) = (r + (t + 1)) % (m + 1) := by
      rw [Nat.mod_add_mod, add_assoc, add_comm 1 t]
    rw [hmod]

private lemma sum_periodic_lt (d p q : ℕ) (hq : q ≤ p) :
    ∑ r ∈ Finset.range (d * p), (if r % p < q then 1 else 0) = d * q := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have hblock : ∑ j ∈ Finset.range p, (if (d * p + j) % p < q then 1 else 0) = q := by
      have h1 : ∀ j ∈ Finset.range p,
          (if (d * p + j) % p < q then 1 else 0) = (if j < q then 1 else 0) := by
        intro j hj
        have hj' : j < p := Finset.mem_range.mp hj
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj']
      rw [Finset.sum_congr rfl h1]
      rw [Finset.sum_boole]
      have hfilt : (Finset.range p).filter (· < q) = Finset.range q := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt, Finset.card_range, Nat.cast_id]
    rw [hblock, Nat.succ_mul]

end OMA_oeis_a054531_R1_H1

theorem OMA.solution : OMA.R_oeis_a054531_R1.H1 := by
  intro n k hk hkn
  have hn1 : 1 ≤ n := le_trans hk hkn
  set d := Nat.gcd n k
  set p := n / d
  set q := k / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right n (by omega)
  have hdp : d * p = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hdq : d * q = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
  have hp_pos : 0 < p := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left n k)) hd_pos
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right n k)) hd_pos
  have hqp : q ≤ p := by
    nlinarith
  refine ⟨hp_pos, ?_⟩
  let f : ℕ → ℕ := fun r => if r % p < q then 1 else 0
  have hf_le : ∀ r, f r ≤ 1 := fun r => by dsimp only [f]; split_ifs <;> omega
  let parts := OMA_oeis_a054531_R1_H1.M n f
  have hpos : ∀ {x}, x ∈ parts → 0 < x := fun hx => (Multiset.mem_filter.mp hx).2
  have hsum : parts.sum = n * (n - 1) / 2 + k := by
    dsimp only [parts]
    rw [OMA_oeis_a054531_R1_H1.M_sum, ← hdp]
    rw [OMA_oeis_a054531_R1_H1.sum_periodic_lt d p q hqp, hdq, hdp]
  refine ⟨⟨parts, fun hx => hpos hx, hsum⟩, ?_⟩
  change OMA.S_oeis_a054531.step^[p] parts = parts
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  dsimp only [parts]
  rw [hm]
  have hne : ∀ t, 1 ≤ m ∨ f (t % (m + 1)) = 1 := by
    intro t
    by_cases hm1 : 1 ≤ m
    · exact Or.inl hm1
    · right
      have hn_eq : n = 1 := by omega
      have hk_eq : k = 1 := by omega
      have hd_eq : d = 1 := by simp [d, hn_eq, hk_eq]
      have hp_eq : p = 1 := by simp [p, hn_eq, hd_eq]
      have hq_eq : q = 1 := by simp [q, hk_eq, hd_eq]
      dsimp only [f]
      rw [hp_eq, hq_eq, Nat.mod_one]
      simp
  rw [OMA_oeis_a054531_R1_H1.step_iterate_M m f hf_le hne p]
  refine OMA_oeis_a054531_R1_H1.M_congr fun r _ => ?_
  have hp_dvd : p ∣ m + 1 := ⟨d, by linarith⟩
  dsimp only [f]
  rw [Nat.mod_mod_of_dvd _ hp_dvd, Nat.add_mod_right]
