import OMAReductions.R_Erdos291_erdos_291_parts_i_R2

open Erdos291 in
theorem OMA.solution : OMA.R_Erdos291_erdos_291_parts_i_R2.H1 := by
  intro h hfin
  obtain ⟨N, hN⟩ := h ({ n : ℕ | Nat.gcd (a n) (L n) = 1 }.ncard + 1)
  have hle := Set.ncard_le_ncard (Set.inter_subset_left (t := Set.Iio N)) hfin
  omega
