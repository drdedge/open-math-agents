import OMAStatements.S_mo_361349

open OMA.S_mo_361349

private def mkSL (a b c d : ZMod 3) (h : a * d - b * c = 1) : G :=
  ⟨!![a, b; c, d], by simpa [Matrix.det_fin_two] using h⟩

private abbrev Q4 := ℕ × ℕ × ℕ × ℕ

private def toQ4 (g : G) : Q4 :=
  ((g.1 0 0).val, (g.1 0 1).val, (g.1 1 0).val, (g.1 1 1).val)

private def mulQ4 (x y : Q4) : Q4 :=
  ((x.1 * y.1 + x.2.1 * y.2.2.1) % 3,
   (x.1 * y.2.1 + x.2.1 * y.2.2.2) % 3,
   (x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1) % 3,
   (x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2) % 3)

private def invQ4 (x : Q4) : Q4 :=
  (x.2.2.2 % 3, (3 - x.2.1 % 3) % 3, (3 - x.2.2.1 % 3) % 3, x.1 % 3)

private def clsQ4 (x : Q4) : Fin 7 :=
  match x with
  | (0, 1, 2, 0) | (0, 2, 1, 0) | (1, 1, 1, 2) | (1, 2, 2, 2) | (2, 1, 1, 1) | (2, 2, 2, 1) => 0
  | (0, 1, 2, 1) | (1, 1, 2, 0) | (2, 0, 2, 2) | (2, 1, 0, 2) => 1
  | (0, 1, 2, 2) | (1, 0, 2, 1) | (1, 1, 0, 1) | (2, 1, 2, 0) => 2
  | (0, 2, 1, 1) | (1, 2, 1, 0) | (2, 0, 1, 2) | (2, 2, 0, 2) => 3
  | (0, 2, 1, 2) | (1, 0, 1, 1) | (1, 2, 0, 1) | (2, 2, 1, 0) => 4
  | (1, 0, 0, 1) => 5
  | _ => 6

private def repQ4 (i : Fin 7) : Q4 :=
  match i with
  | 0 => (0, 1, 2, 0)
  | 1 => (0, 1, 2, 1)
  | 2 => (0, 1, 2, 2)
  | 3 => (0, 2, 1, 1)
  | 4 => (0, 2, 1, 2)
  | 5 => (1, 0, 0, 1)
  | 6 => (2, 0, 0, 2)

private def allQ4 : List Q4 :=
  [(0, 1, 2, 0), (0, 2, 1, 0), (1, 1, 1, 2), (1, 2, 2, 2), (2, 1, 1, 1), (2, 2, 2, 1),
   (0, 1, 2, 1), (1, 1, 2, 0), (2, 0, 2, 2), (2, 1, 0, 2),
   (0, 1, 2, 2), (1, 0, 2, 1), (1, 1, 0, 1), (2, 1, 2, 0),
   (0, 2, 1, 1), (1, 2, 1, 0), (2, 0, 1, 2), (2, 2, 0, 2),
   (0, 2, 1, 2), (1, 0, 1, 1), (1, 2, 0, 1), (2, 2, 1, 0),
   (1, 0, 0, 1), (2, 0, 0, 2)]

private def clsOf (g : G) : Fin 7 := clsQ4 (toQ4 g)

private def repOf (i : Fin 7) : G :=
  match i with
  | 0 => mkSL 0 1 2 0 (by decide)
  | 1 => mkSL 0 1 2 1 (by decide)
  | 2 => mkSL 0 1 2 2 (by decide)
  | 3 => mkSL 0 2 1 1 (by decide)
  | 4 => mkSL 0 2 1 2 (by decide)
  | 5 => mkSL 1 0 0 1 (by decide)
  | 6 => mkSL 2 0 0 2 (by decide)

private def allSL : List G :=
  [ mkSL 0 1 2 0 (by decide), mkSL 0 2 1 0 (by decide),
    mkSL 1 1 1 2 (by decide), mkSL 1 2 2 2 (by decide),
    mkSL 2 1 1 1 (by decide), mkSL 2 2 2 1 (by decide),
    mkSL 0 1 2 1 (by decide), mkSL 1 1 2 0 (by decide),
    mkSL 2 0 2 2 (by decide), mkSL 2 1 0 2 (by decide),
    mkSL 0 1 2 2 (by decide), mkSL 1 0 2 1 (by decide),
    mkSL 1 1 0 1 (by decide), mkSL 2 1 2 0 (by decide),
    mkSL 0 2 1 1 (by decide), mkSL 1 2 1 0 (by decide),
    mkSL 2 0 1 2 (by decide), mkSL 2 2 0 2 (by decide),
    mkSL 0 2 1 2 (by decide), mkSL 1 0 1 1 (by decide),
    mkSL 1 2 0 1 (by decide), mkSL 2 2 1 0 (by decide),
    mkSL 1 0 0 1 (by decide), mkSL 2 0 0 2 (by decide) ]

private lemma zmod3_add_mul_val (a b c d : ZMod 3) :
    (a * b + c * d).val = (a.val * b.val + c.val * d.val) % 3 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl

private lemma zmod3_neg_val (a : ZMod 3) : (-a).val = (3 - a.val % 3) % 3 := by
  fin_cases a <;> rfl

private lemma zmod3_mod_val (a : ZMod 3) : a.val = a.val % 3 := by
  fin_cases a <;> rfl

private lemma toQ4_mul (x y : G) : toQ4 (x * y) = mulQ4 (toQ4 x) (toQ4 y) := by
  change (((x.1 * y.1) 0 0).val, ((x.1 * y.1) 0 1).val,
          ((x.1 * y.1) 1 0).val, ((x.1 * y.1) 1 1).val) =
    mulQ4 (toQ4 x) (toQ4 y)
  simp only [toQ4, mulQ4, Matrix.mul_apply, Fin.sum_univ_two, zmod3_add_mul_val]

private lemma toQ4_inv (x : G) : toQ4 x⁻¹ = invQ4 (toQ4 x) := by
  have h1 : x⁻¹ * x = 1 := inv_mul_cancel x
  have hdet : x.1 0 0 * x.1 1 1 - x.1 0 1 * x.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact x.2
  let y : G := mkSL (x.1 1 1) (-x.1 0 1) (-x.1 1 0) (x.1 0 0) (by linear_combination hdet)
  have hyx : y * x = 1 := by
    apply Subtype.ext
    ext i j
    change (y.1 * x.1) i j = (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j
    fin_cases i <;> fin_cases j <;>
      simp [y, mkSL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet
  have hy : x⁻¹ = y := by
    calc x⁻¹ = x⁻¹ * 1 := (mul_one _).symm
      _ = x⁻¹ * (x * y) := by
          have hxy : x * y = 1 := by
            apply Subtype.ext; ext i j
            change (x.1 * y.1) i j = (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j
            fin_cases i <;> fin_cases j <;>
              simp [y, mkSL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
            · linear_combination hdet
            · ring
            · ring
            · linear_combination hdet
          rw [hxy]
      _ = (x⁻¹ * x) * y := (mul_assoc _ _ _).symm
      _ = y := by rw [h1, one_mul]
  rw [hy]
  change ((x.1 1 1).val, (-x.1 0 1).val, (-x.1 1 0).val, (x.1 0 0).val) =
    ((x.1 1 1).val % 3, (3 - (x.1 0 1).val % 3) % 3, (3 - (x.1 1 0).val % 3) % 3, (x.1 0 0).val % 3)
  simp only [zmod3_neg_val, ← zmod3_mod_val]

private lemma toQ4_repOf (i : Fin 7) : toQ4 (repOf i) = repQ4 i := by
  fin_cases i <;> rfl

private lemma toQ4_injective : Function.Injective toQ4 := by
  intro x y h
  apply Subtype.ext
  ext i j
  have h00 : x.1 0 0 = y.1 0 0 := ZMod.val_injective 3 (congrArg (fun q : Q4 => q.1) h)
  have h01 : x.1 0 1 = y.1 0 1 := ZMod.val_injective 3 (congrArg (fun q : Q4 => q.2.1) h)
  have h10 : x.1 1 0 = y.1 1 0 := ZMod.val_injective 3 (congrArg (fun q : Q4 => q.2.2.1) h)
  have h11 : x.1 1 1 = y.1 1 1 := ZMod.val_injective 3 (congrArg (fun q : Q4 => q.2.2.2) h)
  fin_cases i <;> fin_cases j <;> assumption

private lemma allSL_map_toQ4 : allSL.map toQ4 = allQ4 := by decide

private lemma allQ4_nodup : allQ4.Nodup := by decide +kernel

private lemma allSL_nodup : allSL.Nodup := by
  have h := allQ4_nodup
  rw [← allSL_map_toQ4] at h
  exact List.Nodup.of_map toQ4 h

private lemma mem_allQ4 (g : G) : toQ4 g ∈ allQ4 := by
  have h : ∀ a b c d : Fin 3, (a.val * d.val + 2 * (b.val * c.val)) % 3 = 1 →
      (a.val, b.val, c.val, d.val) ∈ allQ4 := by decide +kernel
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.2
  have hmod : ((g.1 0 0).val * (g.1 1 1).val + 2 * ((g.1 0 1).val * (g.1 1 0).val)) % 3 = 1 := by
    have hchk : ∀ a b c d : ZMod 3, a * d - b * c = 1 →
        (a.val * d.val + 2 * (b.val * c.val)) % 3 = 1 := by
      intro a b c d habcd
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        (try rfl) <;> (exfalso; revert habcd; decide)
    exact hchk _ _ _ _ hdet
  exact h ⟨(g.1 0 0).val, ZMod.val_lt _⟩ ⟨(g.1 0 1).val, ZMod.val_lt _⟩
    ⟨(g.1 1 0).val, ZMod.val_lt _⟩ ⟨(g.1 1 1).val, ZMod.val_lt _⟩ hmod

private lemma mem_allSL (g : G) : g ∈ allSL := by
  have h := mem_allQ4 g
  rw [← allSL_map_toQ4, List.mem_map] at h
  obtain ⟨x, hx, hxeq⟩ := h
  exact (toQ4_injective hxeq) ▸ hx

private lemma conj_to_rep_Q4 :
    ∀ x ∈ allQ4, ∃ h ∈ allQ4, mulQ4 (mulQ4 h (repQ4 (clsQ4 x))) (invQ4 h) = x := by
  decide +kernel

private lemma conj_to_rep (g : G) : ∃ h : G, h * repOf (clsOf g) * h⁻¹ = g := by
  obtain ⟨hq, hq_mem, hconj⟩ := conj_to_rep_Q4 (toQ4 g) (mem_allQ4 g)
  rw [← allSL_map_toQ4, List.mem_map] at hq_mem
  obtain ⟨h, _, rfl⟩ := hq_mem
  refine ⟨h, toQ4_injective ?_⟩
  rw [toQ4_mul, toQ4_mul, toQ4_inv, toQ4_repOf]
  exact hconj

private lemma cls_eq_five_iff (g : G) : clsOf g = 5 ↔ g = 1 := by
  have h : ∀ x ∈ allQ4, clsQ4 x = 5 ↔ x = (1, 0, 0, 1) := by decide +kernel
  have h1 := h (toQ4 g) (mem_allQ4 g)
  have h1q : toQ4 (1 : G) = (1, 0, 0, 1) := rfl
  constructor
  · intro hc
    exact toQ4_injective ((h1.mp hc).trans h1q.symm)
  · intro hg
    subst hg
    exact h1.mpr h1q

private lemma central_conj {K : Type*} [Field K] {e : Algebra2 K} (hc : Central e) (h x : G) :
    e.coeff (h * x * h⁻¹) = e.coeff x := by
  have h1 := congrArg (fun f : Algebra2 K => f.coeff (h * x)) (hc h)
  simp only [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply,
    one_mul, mul_one, inv_mul_cancel_left] at h1
  exact h1.symm

private lemma eq_rep_val {K : Type*} [Field K] {e : Algebra2 K} (hc : Central e) (g : G) :
    e.coeff g = e.coeff (repOf (clsOf g)) := by
  obtain ⟨h, hh⟩ := conj_to_rep g
  conv_lhs => rw [← hh]
  exact central_conj hc h (repOf (clsOf g))

private def pairIdxQ4 (i : Fin 7) : List (Fin 7 × Fin 7) :=
  allQ4.map fun x => (clsQ4 x, clsQ4 (mulQ4 (invQ4 x) (repQ4 i)))

private def countFin7 (L : List (Fin 7 × Fin 7)) (p : Fin 7 × Fin 7) : ℕ :=
  L.foldr (fun x acc => if x.1.val == p.1.val && x.2.val == p.2.val then acc + 1 else acc) 0

private def countPair (i j k : Fin 7) : ℕ :=
  countFin7 (pairIdxQ4 i) (j, k)

private lemma countPair_symm : ∀ i j k : Fin 7, countPair i j k = countPair i k j := by
  decide +kernel

private def diagMod (i j : Fin 7) : ℕ :=
  match i, j with
  | 1, 2 | 1, 3 | 2, 1 | 2, 4 | 3, 1 | 3, 4 | 4, 2 | 4, 3 | 5, 5 | 5, 6 => 1
  | _, _ => 0

private lemma countPair_diag_mod : ∀ i j : Fin 7, countPair i j j % 2 = diagMod i j := by
  decide +kernel

private lemma mul_coeff_pairIdx {K : Type*} [Field K] {e : Algebra2 K} (hc : Central e) (i : Fin 7) :
    (e * e).coeff (repOf i) =
      ((pairIdxQ4 i).map fun p => e.coeff (repOf p.1) * e.coeff (repOf p.2)).sum := by
  have huniv : (Finset.univ : Finset G) = allSL.toFinset := by
    ext g; simp [mem_allSL g]
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ => by simp),
    huniv, List.sum_toFinset _ allSL_nodup, pairIdxQ4, ← allSL_map_toQ4, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  dsimp only [Function.comp_apply]
  have h1 := eq_rep_val hc x
  have h2 := eq_rep_val hc (x⁻¹ * repOf i)
  have hcls : clsOf (x⁻¹ * repOf i) = clsQ4 (mulQ4 (invQ4 (toQ4 x)) (repQ4 i)) := by
    unfold clsOf
    rw [toQ4_mul, toQ4_inv, toQ4_repOf]
  rw [h1, h2, hcls]
  rfl

private lemma list_sum_map_eq_sum_count {K : Type*} [Semiring K]
    (L : List (Fin 7 × Fin 7)) (f : Fin 7 × Fin 7 → K) :
    (L.map f).sum = ∑ p : Fin 7 × Fin 7, (countFin7 L p : K) * f p := by
  induction L with
  | nil => simp [countFin7]
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hsplit : ∑ p : Fin 7 × Fin 7, (countFin7 (hd :: tl) p : K) * f p =
          f hd + ∑ p : Fin 7 × Fin 7, (countFin7 tl p : K) * f p := by
        have hstep : ∀ p : Fin 7 × Fin 7,
            (countFin7 (hd :: tl) p : K) * f p =
              (if p = hd then f hd else 0) + (countFin7 tl p : K) * f p := by
          intro p
          have hcons : countFin7 (hd :: tl) p =
              (if hd.1.val == p.1.val && hd.2.val == p.2.val then countFin7 tl p + 1 else countFin7 tl p) := rfl
          rw [hcons]
          by_cases hp : p = hd
          · subst hp
            simp [add_mul, add_comm]
          · have hbool : (hd.1.val == p.1.val && hd.2.val == p.2.val) = false := by
              rw [Bool.and_eq_false_iff]
              by_contra h
              push_neg at h
              have h1 : hd.1 = p.1 := Fin.ext (beq_iff_eq.mp (Bool.eq_true_of_not_eq_false h.1))
              have h2 : hd.2 = p.2 := Fin.ext (beq_iff_eq.mp (Bool.eq_true_of_not_eq_false h.2))
              exact hp (Prod.ext h1.symm h2.symm)
            simp [hbool, hp]
        simp_rw [hstep, Finset.sum_add_distrib]
        congr 1
        simp
      exact hsplit.symm

private lemma natCast_mod_two {K : Type*} [Field K] [CharP K 2] (n : ℕ) :
    (n : K) = ((n % 2 : ℕ) : K) := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  have hcast : (n : K) = (2 : K) * ((n / 2 : ℕ) : K) + ((n % 2 : ℕ) : K) := by
    conv_lhs => rw [hdiv]
    push_cast
    rfl
  rw [hcast, h2, zero_mul, zero_add]

private lemma sum_pairIdx_charTwo {K : Type*} [Field K] [CharP K 2] (a : Fin 7 → K) (i : Fin 7) :
    ((pairIdxQ4 i).map fun p => a p.1 * a p.2).sum =
      ∑ j : Fin 7, (diagMod i j : K) * (a j * a j) := by
  rw [list_sum_map_eq_sum_count, Fintype.sum_prod_type]
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hadd_self : ∀ x : K, x + x = 0 := fun x => by
    have : x + x = (2 : K) * x := by ring
    rw [this, h2, zero_mul]
  let M : Fin 7 → Fin 7 → K := fun j k => (countPair i j k : K) * (a j * a k)
  have hMsym : ∀ j k, M j k = M k j := by
    intro j k
    simp only [M, countPair_symm i j k, mul_comm (a j) (a k)]
  have hsum_eq : ∑ j : Fin 7, ∑ k : Fin 7, M j k = ∑ j : Fin 7, M j j := by
    have hsplit : ∀ j : Fin 7, ∑ k : Fin 7, M j k =
        M j j + (∑ k ∈ Finset.univ.filter (fun k => j < k), M j k) +
          (∑ k ∈ Finset.univ.filter (fun k => k < j), M j k) := by
      intro j
      have hunion : (Finset.univ : Finset (Fin 7)) =
          insert j (Finset.univ.filter (fun k => j < k) ∪ Finset.univ.filter (fun k => k < j)) := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          true_and, true_iff]
        rcases lt_trichotomy k j with h | rfl | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h)
      have hdisj : Disjoint (Finset.univ.filter (fun k => j < k))
          (Finset.univ.filter (fun k => k < j)) := by
        rw [Finset.disjoint_filter]
        intro k _ h1 h2; exact absurd (lt_trans h1 h2) (lt_irrefl j)
      have hnotmem : j ∉ Finset.univ.filter (fun k => j < k) ∪ Finset.univ.filter (fun k => k < j) := by
        simp
      conv_lhs => rw [hunion, Finset.sum_insert hnotmem, Finset.sum_union hdisj]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : (∑ j : Fin 7, ∑ k ∈ Finset.univ.filter (fun k => k < j), M j k) =
        ∑ j : Fin 7, ∑ k ∈ Finset.univ.filter (fun k => j < k), M j k := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : j < k
      · simp [h, hMsym k j]
      · simp [h]
    rw [hswap, add_assoc, hadd_self, add_zero]
  change ∑ j : Fin 7, ∑ k : Fin 7, M j k = _
  rw [hsum_eq]
  apply Finset.sum_congr rfl
  intro j _
  simp only [M]
  rw [natCast_mod_two (countPair i j j), countPair_diag_mod]

theorem OMA.solution : type_of% @OMA.S_mo_361349.main := by
  intro K _ _ e hc hidem
  let a : Fin 7 → K := fun i => e.coeff (repOf i)
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hadd_self : ∀ x : K, x + x = 0 := fun x => by
    have : x + x = (2 : K) * x := by ring
    rw [this, h2, zero_mul]
  have heq : ∀ i : Fin 7, a i = ∑ j : Fin 7, (diagMod i j : K) * (a j * a j) := by
    intro i
    have h1 : (e * e).coeff (repOf i) = e.coeff (repOf i) := by rw [hidem]
    change e.coeff (repOf i) = _
    rw [← h1, mul_coeff_pairIdx hc i]
    exact sum_pairIdx_charTwo a i
  have ha0 : a 0 = 0 := by
    have := heq 0
    simpa [Fin.sum_univ_succ, diagMod] using this
  have ha6 : a 6 = 0 := by
    have := heq 6
    simpa [Fin.sum_univ_succ, diagMod] using this
  have ha1 : a 1 = a 2 * a 2 + a 3 * a 3 := by
    have := heq 1
    simpa [Fin.sum_univ_succ, diagMod] using this
  have ha4 : a 4 = a 2 * a 2 + a 3 * a 3 := by
    have := heq 4
    simpa [Fin.sum_univ_succ, diagMod] using this
  have ha2 : a 2 = a 1 * a 1 + a 4 * a 4 := by
    have := heq 2
    simpa [Fin.sum_univ_succ, diagMod] using this
  have ha3 : a 3 = a 1 * a 1 + a 4 * a 4 := by
    have := heq 3
    simpa [Fin.sum_univ_succ, diagMod] using this
  have ha5 : a 5 = a 5 * a 5 + a 6 * a 6 := by
    have := heq 5
    simpa [Fin.sum_univ_succ, diagMod] using this
  have h14 : a 1 = a 4 := ha1.trans ha4.symm
  have ha2_0 : a 2 = 0 := by rw [ha2, h14, hadd_self]
  have ha3_0 : a 3 = 0 := by rw [ha3, h14, hadd_self]
  have ha1_0 : a 1 = 0 := by rw [ha1, ha2_0, ha3_0]; ring
  have ha4_0 : a 4 = 0 := by rw [← h14, ha1_0]
  have ha5_eq : a 5 = a 5 * a 5 := by simpa [ha6] using ha5
  have ha5_sq : a 5 * (a 5 - 1) = 0 := by
    have : a 5 * a 5 - a 5 = 0 := by rw [← ha5_eq, sub_self]
    linear_combination this
  rcases mul_eq_zero.mp ha5_sq with ha5_0 | ha5_1
  · left
    apply MonoidAlgebra.ext
    ext g
    rw [eq_rep_val hc g]
    change a (clsOf g) = 0
    generalize clsOf g = c
    fin_cases c <;> simp [ha0, ha1_0, ha2_0, ha3_0, ha4_0, ha5_0, ha6]
  · right
    have ha5_eq1 : a 5 = 1 := sub_eq_zero.mp ha5_1
    apply MonoidAlgebra.ext
    ext g
    rw [eq_rep_val hc g]
    change a (clsOf g) = (1 : Algebra2 K).coeff g
    rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single_apply]
    by_cases hg : g = 1
    · subst hg
      have h5 : clsOf (1 : G) = 5 := (cls_eq_five_iff 1).mpr rfl
      simp [h5, ha5_eq1]
    · have hne5 : clsOf g ≠ 5 := fun h => hg ((cls_eq_five_iff g).mp h)
      have hne1 : (1 : G) ≠ g := Ne.symm hg
      simp only [hne1, ↓reduceIte]
      generalize h : clsOf g = c
      fin_cases c
      · exact ha0
      · exact ha1_0
      · exact ha2_0
      · exact ha3_0
      · exact ha4_0
      · exact absurd h hne5
      · exact ha6
