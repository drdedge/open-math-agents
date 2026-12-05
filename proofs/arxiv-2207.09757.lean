import OMAStatements.S_arxiv_2207_09757
import Mathlib.Tactic

namespace Proof_arxiv_2207_09757

end Proof_arxiv_2207_09757

open Proof_arxiv_2207_09757 OMA.S_arxiv_2207_09757

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2207_09757.main) := by
  intro h
  have h1 := h 0 2 (by decide) 1 (by decide)
  norm_num [L, Finset.prod_range_succ, Nat.choose_one_right] at h1
