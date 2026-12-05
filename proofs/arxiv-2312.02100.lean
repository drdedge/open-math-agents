import OMAStatements.S_arxiv_2312_02100

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_02100.main := by
  intro R _ p hprime _ t D B htD htB hDB hD
  have hpow : (t * D + B) ^ p = t ^ p * D + B ^ p := by
    rw [add_pow_char_of_commute p (htB.mul_left hDB), htD.mul_pow, hD]
  refine ⟨hpow, ?_⟩
  have hp : p - 1 + 1 = p := Nat.sub_add_cancel hprime.out.pos
  have htp : t ^ (p - 1) * t = t ^ p := by
    rw [← pow_succ, hp]
  rw [hpow, mul_add, ← mul_assoc (t ^ (p - 1)) t D, htp]
  abel
