import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3

-- Credit: @drdedge
-- uses note #214628
-- The joint divisibility target follows @Masselorc’s note #214628 and the 5-or-7 precursor of @strantalis in PR #40833.
-- The proof uses @adammcarter’s merged unitary-product and prime-chain estimates.
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
namespace ForcedSmall

def A (p : ℕ) : ℚ := 1+1/(p:ℚ)
def B (p : ℕ) : ℚ := (p+1:ℚ)/(p-1)
def table : Finset ℕ := {5,7,11,13,17,19,23,31,37,43,47,53,61,67,71,73,101,107,127,137,191,211,257,281,283,383,401,421,431,487}
def tab (p : ℕ) : ℚ := match p with
  | 5 => 112/85
  | 7 => 64/51
  | 11 => 1728/1541
  | 13 => 56/51
  | 17 => 576144/534533
  | 19 => 56/51
  | 23 => 96/91
  | 31 => 2048512/1947513
  | 37 => 266/255
  | 43 => 1584/1541
  | 47 => 192/187
  | 53 => 576144/561193
  | 61 => 64016/62823
  | 67 => 544136/534533
  | 71 => 54/53
  | 73 => 259/255
  | 101 => 85/84
  | 107 => 81/80
  | 127 => 96/95
  | 137 => 92/91
  | 191 => 256064/254603
  | 211 => 1696424/1683579
  | 257 => 1548/1541
  | 281 => 188/187
  | 283 => 213/212
  | 383 => 256/255
  | 401 => 536134/534533
  | 421 => 1688422/1683579
  | 431 => 288/287
  | 487 => 1952488/1947513
  | _ => 1

def β (p : ℕ) : ℚ := if p∈table then tab p else B p


end ForcedSmall
open Finset
namespace ForcedSmall
def value (x : ℕ×ℕ) : ℕ := 2^(x.1+1)*3^x.2
def sieve (p : ℕ) : Bool := ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97] : List ℕ).all (fun d => p%d != 0 || d == p)
def boxWeight (b : ℕ) (x : ℕ×ℕ) : ℚ :=
  let p := value x - 1
  if 5≤p ∧ p≠b ∧ sieve p then β p else 1

theorem prime_sieve {p : ℕ} (hp : p.Prime) : sieve p = true := by
  apply List.all_eq_true.mpr
  intro d hd
  have h2 : 2≤d := (show ∀d∈([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97] : List ℕ),2≤d by decide +kernel) d hd
  by_cases hdiv : p%d=0
  · have eq := ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hdiv)).resolve_left (by omega)
    simp [eq]
  · simp [hdiv]

private def row (b i : ℕ) : ℚ := ∏ j∈range 8,boxWeight b (i,j)

private theorem row5_0 : row 5 0 = 362978477202816/327873962410817 := by decide +kernel
private theorem row5_1 : row 5 1 = 18596183472/16341573025 := by decide +kernel
private theorem row5_2 : row 5 2 = 35831808/26483093 := by decide +kernel
private theorem row5_3 : row 5 3 = 322486272/312943939 := by decide +kernel
private theorem row5_4 : row 5 4 = 4459164736684032/4225872841933085 := by decide +kernel
private theorem row5_5 : row 5 5 = 139348898021376/138534030598475 := by decide +kernel
private theorem row5_6 : row 5 6 = 4718592/4643125 := by decide +kernel
private theorem row5_7 : row 5 7 = 10030613004288/10027280774015 := by decide +kernel
private theorem row5_8 : row 5 8 = 11609505792/11608925185 := by decide +kernel
private theorem row5_9 : row 5 9 = 13824/13823 := by decide +kernel
private theorem row5_10 : row 5 10 = 63403380965376/63381722962943 := by decide +kernel
private theorem row5_11 : row 5 11 = 41085390865563648/41083070116018175 := by decide +kernel
private theorem row7_0 : row 7 0 = 40653589446715392/27869286804919445 := by decide +kernel
private theorem row7_1 : row 7 1 = 18596183472/16341573025 := by decide +kernel
private theorem row7_2 : row 7 2 = 1679616/1557829 := by decide +kernel
private theorem row7_3 : row 7 3 = 322486272/312943939 := by decide +kernel
private theorem row7_4 : row 7 4 = 4459164736684032/4225872841933085 := by decide +kernel
private theorem row7_5 : row 7 5 = 139348898021376/138534030598475 := by decide +kernel
private theorem row7_6 : row 7 6 = 4718592/4643125 := by decide +kernel
private theorem row7_7 : row 7 7 = 10030613004288/10027280774015 := by decide +kernel
private theorem row7_8 : row 7 8 = 11609505792/11608925185 := by decide +kernel
private theorem row7_9 : row 7 9 = 13824/13823 := by decide +kernel
private theorem row7_10 : row 7 10 = 63403380965376/63381722962943 := by decide +kernel
private theorem row7_11 : row 7 11 = 41085390865563648/41083070116018175 := by decide +kernel
theorem box_cert (b : ℕ) (hb : b=5 ∨ b=7) :
    ∏x∈(range 12 ×ˢ range 8),boxWeight b x ≤ 249/125 := by
  rw [prod_product]
  change (∏i∈range 12,row b i)≤249/125
  rcases hb with rfl|rfl
  · norm_num [prod_range_succ,row5_0,row5_1,row5_2,row5_3,row5_4,row5_5,row5_6,row5_7,row5_8,row5_9,row5_10,row5_11]
  · norm_num [prod_range_succ,row7_0,row7_1,row7_2,row7_3,row7_4,row7_5,row7_6,row7_7,row7_8,row7_9,row7_10,row7_11]
end ForcedSmall
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
namespace ForcedSmall
theorem fallback {c : ℕ} (h : c∉table) : β c=B c := by
  simp [β,h]

theorem β_bounds {p : ℕ} (hp : 2≤p) : A p≤β p ∧ β p≤B p := by
  by_cases hd : p∈table
  · exact (show ∀i∈table,A i≤β i ∧ β i≤B i by decide +kernel) p hd
  rw [fallback hd]
  exact ⟨one_add_le_B hp,le_rfl⟩

set_option maxRecDepth 14000 in
private theorem row5 : ∀j∈range 21,2≤5*j-1 → sieve (5*j-1) = true → A 5*β (5*j-1)≤β 5 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row7 : ∀j∈range 21,2≤7*j-1 → sieve (7*j-1) = true → A 7*β (7*j-1)≤β 7 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row11 : ∀j∈range 21,2≤11*j-1 → sieve (11*j-1) = true → A 11*β (11*j-1)≤β 11 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row13 : ∀j∈range 21,2≤13*j-1 → sieve (13*j-1) = true → A 13*β (13*j-1)≤β 13 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row17 : ∀j∈range 21,2≤17*j-1 → sieve (17*j-1) = true → A 17*β (17*j-1)≤β 17 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row19 : ∀j∈range 21,2≤19*j-1 → sieve (19*j-1) = true → A 19*β (19*j-1)≤β 19 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row23 : ∀j∈range 21,2≤23*j-1 → sieve (23*j-1) = true → A 23*β (23*j-1)≤β 23 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row31 : ∀j∈range 21,2≤31*j-1 → sieve (31*j-1) = true → A 31*β (31*j-1)≤β 31 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row37 : ∀j∈range 21,2≤37*j-1 → sieve (37*j-1) = true → A 37*β (37*j-1)≤β 37 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row43 : ∀j∈range 21,2≤43*j-1 → sieve (43*j-1) = true → A 43*β (43*j-1)≤β 43 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row47 : ∀j∈range 21,2≤47*j-1 → sieve (47*j-1) = true → A 47*β (47*j-1)≤β 47 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row53 : ∀j∈range 21,2≤53*j-1 → sieve (53*j-1) = true → A 53*β (53*j-1)≤β 53 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row61 : ∀j∈range 21,2≤61*j-1 → sieve (61*j-1) = true → A 61*β (61*j-1)≤β 61 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row67 : ∀j∈range 21,2≤67*j-1 → sieve (67*j-1) = true → A 67*β (67*j-1)≤β 67 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row71 : ∀j∈range 21,2≤71*j-1 → sieve (71*j-1) = true → A 71*β (71*j-1)≤β 71 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row73 : ∀j∈range 21,2≤73*j-1 → sieve (73*j-1) = true → A 73*β (73*j-1)≤β 73 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row101 : ∀j∈range 21,2≤101*j-1 → sieve (101*j-1) = true → A 101*β (101*j-1)≤β 101 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row107 : ∀j∈range 21,2≤107*j-1 → sieve (107*j-1) = true → A 107*β (107*j-1)≤β 107 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row127 : ∀j∈range 21,2≤127*j-1 → sieve (127*j-1) = true → A 127*β (127*j-1)≤β 127 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row137 : ∀j∈range 21,2≤137*j-1 → sieve (137*j-1) = true → A 137*β (137*j-1)≤β 137 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row191 : ∀j∈range 21,2≤191*j-1 → sieve (191*j-1) = true → A 191*β (191*j-1)≤β 191 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row211 : ∀j∈range 21,2≤211*j-1 → sieve (211*j-1) = true → A 211*β (211*j-1)≤β 211 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row257 : ∀j∈range 21,2≤257*j-1 → sieve (257*j-1) = true → A 257*β (257*j-1)≤β 257 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row281 : ∀j∈range 21,2≤281*j-1 → sieve (281*j-1) = true → A 281*β (281*j-1)≤β 281 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row283 : ∀j∈range 21,2≤283*j-1 → sieve (283*j-1) = true → A 283*β (283*j-1)≤β 283 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row383 : ∀j∈range 21,2≤383*j-1 → sieve (383*j-1) = true → A 383*β (383*j-1)≤β 383 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row401 : ∀j∈range 21,2≤401*j-1 → sieve (401*j-1) = true → A 401*β (401*j-1)≤β 401 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row421 : ∀j∈range 21,2≤421*j-1 → sieve (421*j-1) = true → A 421*β (421*j-1)≤β 421 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row431 : ∀j∈range 21,2≤431*j-1 → sieve (431*j-1) = true → A 431*β (431*j-1)≤β 431 := by decide +kernel
set_option maxRecDepth 14000 in
private theorem row487 : ∀j∈range 21,2≤487*j-1 → sieve (487*j-1) = true → A 487*β (487*j-1)≤β 487 := by decide +kernel

set_option maxRecDepth 11000 in
set_option maxHeartbeats 1500000 in
theorem β_step {p c : ℕ} (hp : p.Prime) (hd : c∣p+1) (hneq : β c ≠ B c) :
    A c * β p ≤ β c := by
  have hc : c∈table := by by_contra ha;exact hneq (fallback ha)
  have hfour : 2≤21*c-1 := (show ∀i∈table,2≤21*i-1 by decide +kernel) c hc
  have hcap := (show ∀i∈table,A i*B (21*i-1)≤β i by decide +kernel) c hc
  by_cases hb : 21*c-1 ≤ p
  · exact (mul_le_mul_of_nonneg_left ((β_bounds hp.two_le).2.trans (B_anti hfour hb)) (by unfold A;positivity)).trans hcap
  obtain ⟨k,hk⟩ := hd
  have kl : k<21 := by
    by_contra! hl
    have lower := Nat.mul_le_mul_right c hl
    rw [mul_comm k c] at lower;omega
  have he : c*k-1=p := by omega
  have finite : ∀ (i : ℕ), i∈table → ∀ (j : ℕ), j∈range 21 → (2 ≤ i*j-1) → sieve (i*j-1) = true → A i*β (i*j-1)≤β i := by
    intro i hi
    simp only [table,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact row5
    · exact row7
    · exact row11
    · exact row13
    · exact row17
    · exact row19
    · exact row23
    · exact row31
    · exact row37
    · exact row43
    · exact row47
    · exact row53
    · exact row61
    · exact row67
    · exact row71
    · exact row73
    · exact row101
    · exact row107
    · exact row127
    · exact row137
    · exact row191
    · exact row211
    · exact row257
    · exact row281
    · exact row283
    · exact row383
    · exact row401
    · exact row421
    · exact row431
    · exact row487

  exact he ▸ (finite c hc k (mem_range.mpr kl) (he.symm ▸ hp.two_le) (he.symm ▸ prime_sieve hp))


end ForcedSmall
open Finset
namespace ForcedSmall

def tailWeight (x : ℕ×ℕ) : ℚ := 2*(1/2:ℚ)^x.1*(1/3:ℚ)^x.2

-- The two geometric strips adapt @strantalis's PR 40833.
theorem tail_sum {s : Finset (ℕ×ℕ)} (hout : ∀x∈s,x ∉ (range 12 ×ˢ range 8)) :
    ∑x∈s,tailWeight x < 1/400 := by
  let box : Finset (ℕ×ℕ) := range 12 ×ˢ range 8
  have geom (c : ℚ) (pos : 0≤c) (small : c<1) (N : ℕ) :
      ∑ i∈range N,c^i ≤ (1-c)⁻¹ := by
    have eq : (∑ i∈range N,c^i)*(1-c)=1-c^N := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ,pow_succ]
        linear_combination ih
    rw [←one_div,le_div_iff₀ (by linarith)]
    linarith [pow_nonneg pos N]
  have grid_sum (s : Finset (ℕ × ℕ)) : ∑ x∈s,tailWeight x ≤ 6 := by
    let M := s.sup Prod.fst + 1
    let N := s.sup Prod.snd + 1
    have sub : s⊆range M ×ˢ range N := by
      intro x hx
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=Prod.fst) hx)),
        mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=Prod.snd) hx))⟩
    apply le_trans (sum_le_sum_of_subset_of_nonneg sub (by intro i _ _; dsimp [tailWeight]; positivity))
    rw [sum_product]
    simp only [tailWeight,←mul_sum,←sum_mul]
    have h1 := geom (1/2) (by norm_num) (by norm_num) M
    have h2 := geom (1/3) (by norm_num) (by norm_num) N
    norm_num at h1 h2
    calc
      _ ≤ 2*2*(3/2:ℚ) := by gcongr
      _ = _ := by norm_num
 
  have shift_first (s : Finset (ℕ × ℕ)) (high : ∀ x∈s,12≤x.1) :
      ∑ x∈s,tailWeight x ≤ 6/2^12 := by
    let f (x : (ℕ × ℕ)) : (ℕ × ℕ) := (x.1-12,x.2)
    have inj : Set.InjOn f s := by
      intro x hx y hy eq
      have a := congrArg Prod.fst eq
      have b := congrArg Prod.snd eq
      dsimp [f] at a b
      exact Prod.ext (by have := high x hx; have := high y hy; omega) b
    have h := grid_sum (s.image f)
    rw [sum_image inj] at h
    have same (x : (ℕ × ℕ)) (mem : x∈s) : tailWeight x = (1/2:ℚ)^12*tailWeight (f x) := by
      have eq : x.1=12+(x.1-12) := by have := high x mem; omega
      dsimp [tailWeight,f]; nth_rw 1 [eq]; rw [pow_add]; ring
    rw [sum_congr rfl same,←mul_sum]
    norm_num
    linarith
 
  have shift_second (s : Finset (ℕ × ℕ)) (high : ∀ x∈s,8≤x.2) :
      ∑ x∈s,tailWeight x ≤ 6/3^8 := by
    let f (x : (ℕ × ℕ)) : (ℕ × ℕ) := (x.1,x.2-8)
    have inj : Set.InjOn f s := by
      intro x hx y hy eq
      have a := congrArg Prod.fst eq
      have b := congrArg Prod.snd eq
      dsimp [f] at a b
      exact Prod.ext a (by have := high x hx; have := high y hy; omega)
    have h := grid_sum (s.image f)
    rw [sum_image inj] at h
    have same (x : (ℕ × ℕ)) (mem : x∈s) : tailWeight x = (1/3:ℚ)^8*tailWeight (f x) := by
      have eq : x.2=8+(x.2-8) := by have := high x mem; omega
      dsimp [tailWeight,f]; nth_rw 1 [eq]; rw [pow_add]; ring
    rw [sum_congr rfl same,←mul_sum]
    norm_num
    linarith
 
  have tail_sum (s : Finset (ℕ × ℕ)) (out : ∀ x∈s,x∉box) :
      ∑ x∈s,tailWeight x < 1/400 := by
    let t := s.filter (fun x => 12≤x.1)
    have sub : t⊆s := filter_subset ..
    have first := shift_first t (fun x h => (mem_filter.mp h).2)
    have second := shift_second (s\t) (by
      intro x hx
      obtain ⟨ms,mt⟩ := mem_sdiff.mp hx
      have low : x.1<12 := by by_contra! no; exact mt (mem_filter.mpr ⟨ms,no⟩)
      have outside := out x ms
      simp [box,low] at outside
      exact outside)
    rw [←sum_sdiff sub]
    linarith
 
  exact tail_sum s hout

end ForcedSmall
open Finset
namespace ForcedSmall

theorem grid_tail_weight (x : ℕ×ℕ) : tailWeight x = 4/(value x : ℚ) := by
  unfold tailWeight value
  push_cast
  rw [pow_succ]
  simp only [one_div,inv_pow]
  field_simp
  ring

theorem weight_one (b : ℕ) (x : ℕ×ℕ) : 1≤boxWeight b x := by
  unfold boxWeight
  dsimp only
  split_ifs with h
  · have hh := (β_bounds (by omega : 2≤value x-1)).1
    unfold A at hh
    have : (0:ℚ)≤1/((value x-1:ℕ):ℚ) := by positivity
    linarith
  · exact le_rfl

theorem weight_tail (b : ℕ) (x : ℕ×ℕ) : boxWeight b x ≤ 1+tailWeight x := by
  unfold boxWeight
  dsimp only
  split_ifs with h
  · let p := value x-1
    have hp : 5≤p := h.1
    have hval : value x=p+1 := by dsimp [p]; omega
    have hpc : (5:ℚ)≤p := by exact_mod_cast hp
    have hpos : 0<(p:ℚ)-1 := by linarith
    have hpos2 : 0<(p:ℚ)+1 := by linarith
    have heq : B p=1+2/((p:ℚ)-1) := by unfold B;field_simp;ring
    have hh : 2/((p:ℚ)-1)≤4/((p:ℚ)+1) := (div_le_div_iff₀ hpos hpos2).mpr (by linarith)
    rw [grid_tail_weight,hval,Nat.cast_add,Nat.cast_one]
    exact (β_bounds (by omega : 2≤p)).2.trans (heq ▸ add_le_add_right hh 1)
  · have : 0≤tailWeight x := by unfold tailWeight; positivity
    linarith

theorem one_sub_sum_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℚ)
    (hn : ∀i∈s,0≤f i) : (1-∑i∈s,f i)*∏i∈s,(1+f i)≤1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.prod_insert ha]
    have hat := hn a (Finset.mem_insert_self a s)
    have hii := ih (fun i hi => hn i (Finset.mem_insert_of_mem hi))
    have hprod : 0≤∏ i∈s,(1+f i) := Finset.prod_nonneg fun i hi => by
      have := hn i (Finset.mem_insert_of_mem hi);linarith
    have hs := Finset.sum_nonneg (f:=f) (fun i hi => hn i (Finset.mem_insert_of_mem hi))
    nlinarith [mul_nonneg (mul_nonneg hat (add_nonneg hs hat)) hprod]

theorem all_grid (b : ℕ) (hb : b=5 ∨ b=7) (s : Finset (ℕ×ℕ)) :
    ∏x∈s,boxWeight b x ≤ (400/399)*(249/125) := by
  let box : Finset (ℕ×ℕ) := range 12 ×ˢ range 8
  let t := s∩box
  have ht : t⊆s := inter_subset_left
  have hbsub : t⊆box := inter_subset_right
  have hge : ∀x,0≤boxWeight b x := fun x => (zero_le_one.trans (weight_one b x))
  have hcore : ∏x∈t,boxWeight b x ≤ 249/125 :=
    (Finset.prod_le_prod_of_subset_of_one_le hbsub (fun x _ => hge x) (fun x _ _ => weight_one b x)).trans (box_cert b hb)
  have off : ∀x∈s\t,x∉box := by intro x hx hbox; exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,hbox⟩)
  have hsum := tail_sum off
  have hn (x : ℕ×ℕ) : 0≤tailWeight x := by unfold tailWeight;positivity
  have haux := one_sub_sum_bound (s\t) tailWeight (fun x _ => hn x)
  have hpp : 0≤ ∏x∈s\t,(1+tailWeight x) := prod_nonneg fun x _ => by linarith [hn x]
  have hrem : ∏x∈s\t,(1+tailWeight x) ≤ 400/399 := by
    nlinarith [mul_nonneg (show 0≤1/400-∑x∈s\t,tailWeight x by linarith) hpp]
  have hab := (Finset.prod_le_prod (fun x _ => hge x) (fun x _ => weight_tail b x) : (∏x∈s\t,boxWeight b x)≤_).trans hrem
  rw [←prod_sdiff ht]
  exact mul_le_mul hab hcore (prod_nonneg fun x _ => hge x) (by norm_num)

theorem terminal_repr {p : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hL : ∀r : ℕ,r.Prime → r≠2 → r∣p+1 → r∈({3}:Finset ℕ)) :
    value ((p+1).factorization 2-1,(p+1).factorization 3)=p+1 := by
  have hs : (p+1).factorization.support⊆({2,3}:Finset ℕ) := by
    intro r hr
    by_cases h2 : r=2
    · simp [h2]
    · exact mem_insert_of_mem (hL r (Nat.prime_of_mem_primeFactors hr) h2 (Nat.dvd_of_mem_primeFactors hr))
  have e := Nat.prod_factorization_pow_eq_self (by omega : p+1≠0)
  rw [Finsupp.prod_of_support_subset _ hs _ (by intros;simp),prod_insert (by decide),prod_singleton] at e
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2
  have htwo := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) (by omega : 2∣p+1)
  unfold value
  simp only
  rwa [show (p+1).factorization 2-1+1=(p+1).factorization 2 by omega]

theorem terminal_bound (b : ℕ) (hb : b=5 ∨ b=7) {L : Finset ℕ}
    (hp : ∀p∈L,p.Prime ∧ 5≤p ∧ p≠b)
    (hL : ∀p∈L,∀r : ℕ,r.Prime → r≠2 → r∣p+1 → r∈({3}:Finset ℕ)) :
    ∏p∈L,β p ≤ (400/399)*(249/125) := by
  let G := fun p : ℕ => ((p+1).factorization 2-1,(p+1).factorization 3)
  have hval (p : ℕ) (hm : p∈L) : value (G p)=p+1 :=
    terminal_repr (hp p hm).1 (by have := (hp p hm).2.1;omega) (hL p hm)
  have hi : Set.InjOn G L := by
    intro p hp q hq he
    have h := congrArg value he
    rw [hval p hp,hval q hq] at h;omega
  have hu := all_grid b hb (L.image G)
  rw [prod_image hi] at hu
  refine le_trans ?_ hu
  apply le_of_eq
  apply prod_congr rfl
  intro p hm
  simp only [boxWeight,hval p hm,Nat.add_sub_cancel]
  rw [if_pos ⟨(hp p hm).2.1,(hp p hm).2.2,prime_sieve (hp p hm).1⟩]

end ForcedSmall
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
namespace ForcedSmall

theorem require_both {a e : ℕ} {P : Finset ℕ} (ha : 10≤a) (he : 10≤e)
    (hP : ∀p∈P,p.Prime ∧ p≠2) (h3 : 3∉P)
    (E : (2^a+1)*(1+3^e)*∏p∈P,(p+1) = 2^(a+1)*3^e*∏p∈P,p) : 5∈P ∧ 7∈P := by
  obtain ⟨L,hLP,hL,lower⟩ := master_gen hP (prime_dvd_three_pow (e:=e)) (by positivity) E β
    (fun p hp => β_bounds (hP p hp).1.two_le)
    (fun p hp c _ hd _ hn => β_step (hP p hp).1 hd hn)
  have five (p : ℕ) (hp : p∈P) : 5≤p := by
    have pp := (hP p hp).1
    have h2 := (hP p hp).2
    have h3p : p≠3 := fun h => h3 (h ▸ hp)
    by_contra! hsmall
    have cert : ∀i∈range 5,i.Prime → i≠2 → i≠3 → False := by decide +kernel
    exact cert p (mem_range.mpr hsmall) pp h2 h3p
  have exp2 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
  have exp3 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤3) he
  norm_num at exp2 exp3
  have m2 : 1+1/(2:ℚ)^a ≤ 1+1/1024 := add_le_add_right (one_div_le_one_div_of_le (by norm_num) exp2) _
  have m3 : ((1+3^e:ℕ):ℚ)/((3^e:ℕ):ℚ) ≤ 1+1/59049 := by
    push_cast
    rw [add_div,div_self (by positivity : (3:ℚ)^e≠0),add_comm]
    exact add_le_add_right (one_div_le_one_div_of_le (by norm_num) exp3) _
  have ppos : 0≤∏p∈L,β p := prod_nonneg (fun p hp =>
    (show 0≤A p by unfold A;positivity).trans (β_bounds (hP p (hLP hp)).1.two_le).1)
  have fac := mul_le_mul m2 m3 (by positivity) (by norm_num)
  have must (b : ℕ) (hb : b=5 ∨ b=7) : b∈P := by
    by_contra hh
    have upper := terminal_bound b hb (L:=L) (fun p hp =>
      ⟨(hP p (hLP hp)).1,five p (hLP hp),fun hh' => hh (hh' ▸ hLP hp)⟩) hL
    have contradiction := lower.trans (mul_le_mul fac upper ppos (by norm_num))
    norm_num at contradiction
  exact ⟨must 5 (Or.inl rfl),must 7 (Or.inr rfl)⟩

theorem thirtyfive_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (he : 10≤n.factorization 3) (ha : 10≤n.factorization 2) : 35∣n := by
  have nz := hn.2.ne'
  have h3 : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    Nat.dvd_of_factorization_pos (by omega),nz⟩
  have hs (p : ℕ) (hp : p∈n.primeFactors) (h2 : p≠2) (h3 : p≠3) : n.factorization p=1 := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have lo := pp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hp)
    have hi : ¬2≤n.factorization p := fun hh => h3 ((hrep p).mp ⟨pp,h2,(pp.pow_dvd_iff_le_factorization nz).mpr hh⟩)
    omega
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3 (by decide) hs
  obtain ⟨h5,h7⟩ := require_both ha he hP (by simp) E
  have hd5 := Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp h5).1)
  have hd7 := Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp h7).1)
  exact (by decide : Nat.Coprime 5 7).mul_dvd_of_dvd_of_dvd hd5 hd7

end ForcedSmall

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3.H1 := fun _ hn hs he ha => ForcedSmall.thirtyfive_dvd hn hs he ha
