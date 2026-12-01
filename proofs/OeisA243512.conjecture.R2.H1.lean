import OMAReductions.R_OeisA243512_conjecture_R2

open Finset OeisA243512
open scoped ArithmeticFunction.sigma

private lemma abundancyDiff_mul_gcd_add (i : ℕ) (hi : 0 < i) :
    abundancyDiff i * i.gcd (σ 1 i) + i = σ 1 i := by
  have hi0 : i ≠ 0 := hi.ne'
  have hS_eq : ∑ d ∈ i.divisors, d = σ 1 i := by
    simp [ArithmeticFunction.sigma_apply]
  have hi_le_S : i ≤ σ 1 i := by
    rw [← hS_eq]
    exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, hi0⟩)
  have hS_int : (∑ d ∈ i.divisors, (d : ℤ)) = (σ 1 i : ℤ) := by
    rw [← Nat.cast_sum, hS_eq]
  unfold abundancyDiff
  rw [if_neg hi0, hS_int]
  set S := σ 1 i
  set r : ℚ := mkRat S i
  have hr_eq : r = (S : ℚ) / (i : ℚ) := by
    simp only [r, Rat.mkRat_eq_div, Int.cast_natCast]
  have hr_ge1 : (1 : ℚ) ≤ r := by
    rw [hr_eq, le_div_iff₀ (Nat.cast_pos.mpr hi), one_mul]
    exact_mod_cast hi_le_S
  have hden_pos : 0 < r.den := r.pos
  have hnum_ge_den : (r.den : ℤ) ≤ r.num := by
    have h1 : (1 : ℚ) ≤ (r.num : ℚ) / (r.den : ℚ) := by rwa [Rat.num_div_den]
    rw [le_div_iff₀ (Nat.cast_pos.mpr hden_pos), one_mul] at h1
    exact_mod_cast h1
  have hnum_nonneg : 0 ≤ r.num := by omega
  set a : ℕ := r.num.toNat
  set b : ℕ := r.den
  have ha_cast : (a : ℤ) = r.num := Int.toNat_of_nonneg hnum_nonneg
  have hb_le_a : b ≤ a := by omega
  have htoNat : (r.num - (r.den : ℤ)).toNat = a - b := by omega
  rw [htoNat]
  -- Cross-multiply r.num / r.den = S / i in ℚ, then cast to ℕ
  have hcross_q : (a : ℚ) * (i : ℚ) = (S : ℚ) * (b : ℚ) := by
    have hq : (a : ℚ) / (b : ℚ) = (S : ℚ) / (i : ℚ) := by
      rw [← hr_eq, ← Rat.num_div_den r]
      have : (a : ℚ) = (r.num : ℚ) := by exact_mod_cast ha_cast
      rw [this]
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
    have hi0q : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hi0
    field_simp at hq
    linarith
  have hcross : a * i = S * b := by exact_mod_cast hcross_q
  have hcop_ab : Nat.Coprime a b := by
    have hred : Nat.Coprime r.num.natAbs r.den := r.reduced
    have : r.num.natAbs = a := by omega
    rwa [this] at hred
  set g := i.gcd S
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left S hi
  have hgi : g ∣ i := Nat.gcd_dvd_left i S
  have hgS : g ∣ S := Nat.gcd_dvd_right i S
  have hcop_div : Nat.Coprime (i / g) (S / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcross_div : a * (i / g) = (S / g) * b := by
    apply Nat.eq_of_mul_eq_mul_right hg_pos
    calc a * (i / g) * g = a * ((i / g) * g) := by ring
      _ = a * i := by rw [Nat.div_mul_cancel hgi]
      _ = S * b := hcross
      _ = ((S / g) * g) * b := by rw [Nat.div_mul_cancel hgS]
      _ = (S / g) * b * g := by ring
  have ha_dvd : a ∣ S / g := by
    have h1 : a ∣ (S / g) * b := ⟨i / g, hcross_div.symm⟩
    exact hcop_ab.dvd_of_dvd_mul_right h1
  have hS_dvd : S / g ∣ a := by
    have h1 : S / g ∣ a * (i / g) := ⟨b, hcross_div⟩
    exact hcop_div.symm.dvd_of_dvd_mul_right h1
  have ha_eq : a = S / g := Nat.dvd_antisymm ha_dvd hS_dvd
  have hb_eq : b = i / g := by
    have hSg_pos : 0 < S / g := by
      have : g ≤ S := Nat.le_of_dvd (by omega) hgS
      exact Nat.div_pos this hg_pos
    rw [ha_eq] at hcross_div
    exact (Nat.eq_of_mul_eq_mul_left hSg_pos hcross_div).symm
  have hmul : (a - b) * g + b * g = a * g := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hb_le_a]
  have hbg : b * g = i := by rw [hb_eq, Nat.div_mul_cancel hgi]
  have hag : a * g = S := by rw [ha_eq, Nat.div_mul_cancel hgS]
  rw [hbg, hag] at hmul
  exact hmul

theorem OMA.solution : OMA.R_OeisA243512_conjecture_R2.H1 := by
  intro m p e hm hp hpm
  dsimp only
  set s := σ 1 m
  set u := ∑ j ∈ range (e + 1), p ^ j
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hcop_mp : Nat.Coprime m p := (hp.coprime_iff_not_dvd.mpr hpm).symm
  have hcop_mpe : Nat.Coprime m (p ^ e) := hcop_mp.pow_right e
  have hsigma : σ 1 (m * p ^ e) = s * u := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_mpe,
      ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have hcop_pu : Nat.Coprime p u := by
    rw [hp.coprime_iff_not_dvd]
    intro hdvd
    have hu_split : u = 1 + p * ∑ j ∈ range e, p ^ j := by
      simp only [u, Finset.sum_range_succ', pow_zero, pow_succ', ← Finset.mul_sum]
      ring
    rw [hu_split] at hdvd
    have h1 : p ∣ 1 := (Nat.dvd_add_left (dvd_mul_right p _)).mp hdvd
    exact hp.not_dvd_one h1
  have hcop_peu : Nat.Coprime (p ^ e) u := hcop_pu.pow_left e
  have hgcd_pe : (p ^ e).gcd (s * u) = (p ^ e).gcd s := by
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      have hcop_g : ((p ^ e).gcd (s * u)).Coprime u :=
        hcop_peu.coprime_dvd_left (Nat.gcd_dvd_left _ _)
      exact hcop_g.dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _)
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) u)
  have hgcd : (m * p ^ e).gcd (s * u) = m.gcd (s * u) * (p ^ e).gcd s := by
    rw [Nat.gcd_comm (m * p ^ e), hcop_mpe.gcd_mul (s * u),
      Nat.gcd_comm (s * u) m, Nat.gcd_comm (s * u) (p ^ e), hgcd_pe]
  have hmain := abundancyDiff_mul_gcd_add (m * p ^ e) (Nat.mul_pos hm hpe_pos)
  rwa [hsigma, hgcd] at hmain
