import OMAStatements.S_mo_323735
import Mathlib

open OMA.S_mo_323735 in
theorem OMA.solution : type_of% @OMA.S_mo_323735.main := by
  intro m n k d p h select pick cap hc hj huniform hcap
  have memE : ∀ f, f ∈ embeddings p h ↔ Embeds p h f := by
    intro f
    simp [embeddings]
  have A : ∀ f, Embeds p h f → ∀ i, f i ∈ pool p h f i (select f i) := by
    intro f hf i
    have hji := hj f i
    have hgoal : candidate p h f i (select f i) (f i) := by
      refine ⟨hf.2.1 i, ?_⟩
      generalize select f i = s at hji
      cases s with
      | tagOnly => trivial
      | loopAt key =>
        have hji' : 0 < p.arcs i i key := hji
        exact lt_of_lt_of_le hji' (hf.2.2 i i key)
      | fromEarlier j key =>
        have hji' : j < i ∧ 0 < p.arcs j i key := hji
        exact lt_of_lt_of_le hji'.2 (hf.2.2 j i key)
      | toEarlier j key =>
        have hji' : j < i ∧ 0 < p.arcs i j key := hji
        exact lt_of_lt_of_le hji'.2 (hf.2.2 i j key)
    simp only [pool, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hgoal
  have key2 : ∀ f, Embeds p h f →
      (traces pick f).card * (∏ i, (pool p h f i (select f i)).card) = d ^ m := by
    intro f hf
    have h1 : (traces pick f).card = ∏ i, (tickets pick f i).card := by
      unfold traces
      exact Fintype.card_piFinset _
    rw [h1, ← Finset.prod_mul_distrib]
    have h2 : ∀ i, (tickets pick f i).card * (pool p h f i (select f i)).card = d :=
      fun i => huniform f i (f i) (A f hf i)
    rw [Finset.prod_congr rfl (fun i _ => h2 i)]
    simp
  have hdisj : ∀ f ∈ embeddings p h, ∀ g ∈ embeddings p h, f ≠ g →
      Disjoint (traces pick f) (traces pick g) := by
    intro f _ g _ hne
    rw [Finset.disjoint_left]
    intro τ hτf hτg
    apply hne
    have hτf' : ∀ i, τ i ∈ tickets pick f i := Fintype.mem_piFinset.mp hτf
    have hτg' : ∀ i, τ i ∈ tickets pick g i := Fintype.mem_piFinset.mp hτg
    have H : ∀ N : ℕ, ∀ i : Fin m, i.val < N → f i = g i := by
      intro N
      induction N with
      | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
      | succ N ih =>
        intro i hi
        have hprev : ∀ j, j < i → f j = g j := fun j hj' =>
          ih j (by have := Fin.lt_def.mp hj'; omega)
        have e := hc f g i hprev (τ i)
        have e1 : pick f i (τ i) = some (f i) := by
          have := hτf' i
          simpa [tickets] using this
        have e2 : pick g i (τ i) = some (g i) := by
          have := hτg' i
          simpa [tickets] using this
        rw [e1, e2] at e
        exact Option.some.inj e
    exact funext fun i => H (i.val + 1) i (Nat.lt_succ_self _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f
    constructor
    · intro hE i
      obtain ⟨hinj, htag, harc⟩ := hE
      exact ⟨htag i, fun j hj' heq => (ne_of_lt hj') (hinj heq),
        fun j _ key => ⟨harc j i key, harc i j key⟩⟩
    · intro hs
      refine ⟨?_, fun i => (hs i).1, fun i j key => ?_⟩
      · intro a b hab
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact (hs b).2.1 a hlt hab
        · exact (hs a).2.1 b hlt hab.symm
      · rcases le_total i j with hij | hij
        · exact ((hs j).2.2 i hij key).1
        · exact ((hs i).2.2 j hij key).2
  · intro f hf
    exact key2 f ((memE f).1 hf)
  · rw [Finset.sum_congr rfl (fun f hf => key2 f ((memE f).1 hf))]
    simp [Finset.sum_const]
  · rw [Finset.card_biUnion hdisj, Finset.sum_mul]
    calc (embeddings p h).card * d ^ m = ∑ f ∈ embeddings p h, d ^ m := by
          simp [Finset.sum_const]
      _ ≤ ∑ f ∈ embeddings p h, (traces pick f).card * ∏ i, cap i := by
          refine Finset.sum_le_sum (fun f hf => ?_)
          rw [← key2 f ((memE f).1 hf)]
          exact Nat.mul_le_mul_left _
            (Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => hcap f i))
