import OMAStatements.S_mo_364633

open Equiv OMA.S_mo_364633

private def buildS {p q : ℕ} (c d : Cols p q) (r : Rows p q)
    (hr : ∀ i k, c (r i k) i = d k i) : Rows p q :=
  fun j =>
    { toFun := fun k' => (r ((c k').symm j)).symm k'
      invFun := fun k => r ((d k).symm j) k
      left_inv := fun k' => by
        dsimp only
        set i := (c k').symm j
        set k := (r i).symm k'
        have hrik : r i k = k' := (r i).apply_symm_apply k'
        have hdki : d k i = j := by
          rw [← hr i k, hrik]
          exact (c k').apply_symm_apply j
        have hdi : (d k).symm j = i := by
          rw [← hdki, (d k).symm_apply_apply]
        rw [hdi, hrik]
      right_inv := fun k => by
        dsimp only
        set i := (d k).symm j
        have hck : c (r i k) i = j := by
          rw [hr i k]
          exact (d k).apply_symm_apply j
        have hci : (c (r i k)).symm j = i := by
          rw [← hck, (c (r i k)).symm_apply_apply]
        rw [hci, (r i).symm_apply_apply] }

private def equivSigma {p q : ℕ} :
    {w : Cols p q × Cols p q × Rows p q × Rows p q //
      ∀ x, row w.2.2.2 (col w.1 (row w.2.2.1 x)) = col w.2.1 x} ≃
    Σ (c : Cols p q) (d : Cols p q), {r : Rows p q // ∀ i k, c (r i k) i = d k i} where
  toFun w := ⟨w.1.1, w.1.2.1, ⟨w.1.2.2.1, fun i k => congr_arg Prod.fst (w.2 (i, k))⟩⟩
  invFun x :=
    ⟨(x.1, x.2.1, x.2.2.1, buildS x.1 x.2.1 x.2.2.1 x.2.2.2), fun ⟨i, k⟩ => by
      apply Prod.ext
      · exact x.2.2.2 i k
      · change (x.2.2.1 ((x.1 (x.2.2.1 i k)).symm (x.1 (x.2.2.1 i k) i))).symm (x.2.2.1 i k) = k
        rw [(x.1 (x.2.2.1 i k)).symm_apply_apply, (x.2.2.1 i).symm_apply_apply]⟩
  left_inv := fun ⟨⟨c, d, r, s⟩, h⟩ => by
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    funext j
    apply Equiv.ext
    intro k'
    change (r ((c k').symm j)).symm k' = s j k'
    set i := (c k').symm j
    set k := (r i).symm k'
    have hrik : r i k = k' := (r i).apply_symm_apply k'
    have hck : c (r i k) i = j := by
      rw [hrik]
      exact (c k').apply_symm_apply j
    have hs := congr_arg Prod.snd (h (i, k))
    change s (c (r i k) i) (r i k) = k at hs
    rw [hck, hrik] at hs
    exact hs.symm
  right_inv := fun ⟨_, _, ⟨_, _⟩⟩ => rfl

private def equivFibers {p q : ℕ} (c d : Cols p q) (i : Fin p) :
    {π : Perm (Fin q) // ∀ k, c (π k) i = d k i} ≃
    (∀ j : Fin p, {k : Fin q // d k i = j} ≃ {k' : Fin q // c k' i = j}) where
  toFun π j :=
    { toFun := fun k => ⟨π.1 k.1, (π.2 k.1).trans k.2⟩
      invFun := fun k' => ⟨π.1.symm k'.1, by rw [← π.2 (π.1.symm k'.1), π.1.apply_symm_apply, k'.2]⟩
      left_inv := fun k => Subtype.ext (π.1.symm_apply_apply k.1)
      right_inv := fun k' => Subtype.ext (π.1.apply_symm_apply k'.1) }
  invFun e :=
    ⟨{ toFun := fun k => (e (d k i) ⟨k, rfl⟩).1
       invFun := fun k' => ((e (c k' i)).symm ⟨k', rfl⟩).1
       left_inv := fun k => by
         dsimp only
         have h2 : c (e (d k i) ⟨k, rfl⟩).1 i = d k i := (e (d k i) ⟨k, rfl⟩).2
         have hsym : ∀ (j1 j2 : Fin p) (hj : j1 = j2) (y : {k' : Fin q // c k' i = j1}),
             ((e j1).symm y).1 = ((e j2).symm ⟨y.1, y.2.trans hj⟩).1 := by
           rintro j1 _ rfl y; rfl
         rw [hsym _ _ h2 ⟨(e (d k i) ⟨k, rfl⟩).1, rfl⟩]
         exact congr_arg Subtype.val ((e (d k i)).symm_apply_apply ⟨k, rfl⟩)
       right_inv := fun k' => by
         dsimp only
         have h2 : d ((e (c k' i)).symm ⟨k', rfl⟩).1 i = c k' i :=
           ((e (c k' i)).symm ⟨k', rfl⟩).2
         have hsym : ∀ (j1 j2 : Fin p) (hj : j1 = j2) (y : {k : Fin q // d k i = j1}),
             (e j1 y).1 = (e j2 ⟨y.1, y.2.trans hj⟩).1 := by
           rintro j1 _ rfl y; rfl
         rw [hsym _ _ h2 ⟨((e (c k' i)).symm ⟨k', rfl⟩).1, rfl⟩]
         exact congr_arg Subtype.val ((e (c k' i)).apply_symm_apply ⟨k', rfl⟩) },
     fun k => (e (d k i) ⟨k, rfl⟩).2⟩
  left_inv := fun ⟨π, hπ⟩ => by
    apply Subtype.ext
    ext k
    rfl
  right_inv := fun e => by
    ext j ⟨k, hk⟩
    dsimp only
    subst hk
    rfl

private lemma card_rows_eq_term {p q : ℕ} (c d : Cols p q) :
    Fintype.card {r : Rows p q // ∀ i k, c (r i k) i = d k i} = term c d := by
  classical
  have e1 : {r : Rows p q // ∀ i k, c (r i k) i = d k i} ≃
      (∀ i : Fin p, ∀ j : Fin p, {k : Fin q // d k i = j} ≃ {k' : Fin q // c k' i = j}) :=
    (Equiv.subtypePiEquivPi (p := fun i (π : Perm (Fin q)) => ∀ k, c (π k) i = d k i)).trans
      (Equiv.piCongrRight fun i => equivFibers c d i)
  rw [Fintype.card_congr e1]
  unfold term
  split_ifs with hmult
  · rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hcard : Fintype.card {k : Fin q // d k i = j} = Fintype.card {k' : Fin q // c k' i = j} :=
      (hmult i j).symm
    have eqv : {k : Fin q // d k i = j} ≃ {k' : Fin q // c k' i = j} :=
      Fintype.equivOfCardEq hcard
    rw [Fintype.card_congr (Equiv.equivCongr eqv (Equiv.refl _))]
    exact Fintype.card_perm
  · push_neg at hmult
    obtain ⟨i0, j0, hne⟩ := hmult
    have hempty : IsEmpty (∀ i : Fin p, ∀ j : Fin p,
        {k : Fin q // d k i = j} ≃ {k' : Fin q // c k' i = j}) := by
      refine ⟨fun f => hne ?_⟩
      exact (Fintype.card_congr (f i0 j0)).symm
    exact Fintype.card_eq_zero

theorem OMA.solution : type_of% @OMA.S_mo_364633.main := by
  intro p q
  rw [Nat.card_eq_fintype_card, Fintype.card_congr equivSigma, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact card_rows_eq_term c d
