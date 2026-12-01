import OMAReductions.R_Erdos101_erdos_101_R36

open EuclideanGeometry

private lemma mem_line_iff_exists {p q x : ℝ²} :
    x ∈ line[ℝ, p, q] ↔ ∃ t : ℝ, x = p + t • (q - p) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [← ht, AffineMap.lineMap_apply_module]
    module
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    module

private lemma line_eq_of_mem_mem {p q o a : ℝ²} (ho : o ∈ line[ℝ, p, q])
    (ha : a ∈ line[ℝ, p, q]) (hne : a ≠ o) : line[ℝ, o, a] = line[ℝ, p, q] := by
  have hle1 : line[ℝ, o, a] ≤ line[ℝ, p, q] := by
    rw [affineSpan_le]
    rintro x (rfl | rfl) <;> assumption
  obtain ⟨r, hr⟩ := mem_line_iff_exists.mp ho
  obtain ⟨s, hs⟩ := mem_line_iff_exists.mp ha
  have hrs : s - r ≠ 0 := by
    intro h0
    have hsr : s = r := sub_eq_zero.mp h0
    apply hne
    rw [hs, hr, hsr]
  have hp_mem : p ∈ line[ℝ, o, a] := by
    rw [mem_line_iff_exists]
    refine ⟨-r / (s - r), ?_⟩
    rw [hr, hs]
    have h1 : (p + s • (q - p)) - (p + r • (q - p)) = (s - r) • (q - p) := by module
    rw [h1, smul_smul]
    have hcoef : -r / (s - r) * (s - r) = -r := div_mul_cancel₀ (-r) hrs
    rw [hcoef]
    module
  have hq_mem : q ∈ line[ℝ, o, a] := by
    rw [mem_line_iff_exists]
    refine ⟨(1 - r) / (s - r), ?_⟩
    rw [hr, hs]
    have h1 : (p + s • (q - p)) - (p + r • (q - p)) = (s - r) • (q - p) := by module
    rw [h1, smul_smul]
    have hcoef : (1 - r) / (s - r) * (s - r) = 1 - r := div_mul_cancel₀ (1 - r) hrs
    rw [hcoef]
    module
  have hle2 : line[ℝ, p, q] ≤ line[ℝ, o, a] := by
    rw [affineSpan_le]
    rintro x (rfl | rfl) <;> assumption
  exact le_antisymm hle1 hle2

private lemma indep_of_line_ne {o a b : ℝ²} (ha : a ≠ o) (hb : b ≠ o)
    (hne : line[ℝ, o, a] ≠ line[ℝ, o, b]) :
    ∀ α β : ℝ, α • (a - o) + β • (b - o) = 0 → α = 0 ∧ β = 0 := by
  intro α β h
  by_cases hα : α = 0
  · refine ⟨hα, ?_⟩
    rw [hα, zero_smul, zero_add] at h
    rcases smul_eq_zero.mp h with hβ | hbo
    · exact hβ
    · exact absurd (sub_eq_zero.mp hbo) hb
  · exfalso
    have ha_mem : a ∈ line[ℝ, o, b] := by
      rw [mem_line_iff_exists]
      refine ⟨-β / α, ?_⟩
      have h1 : α • (a - o) = (-β) • (b - o) := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left h
      have h2 : a - o = (-β / α) • (b - o) := by
        have := congrArg (fun v => α⁻¹ • v) h1
        rw [smul_smul, smul_smul, inv_mul_cancel₀ hα, one_smul] at this
        rw [div_eq_inv_mul]
        exact this
      rw [← h2]; abel
    have ho_mem : o ∈ line[ℝ, o, b] := left_mem_affineSpan_pair ℝ o b
    exact hne (line_eq_of_mem_mem ho_mem ha_mem ha)

private lemma desargues_edge {o a b a' b' q : ℝ²} {ta tb : ℝ}
    (ha : a ≠ o) (hb : b ≠ o)
    (hta0 : ta ≠ 0) (hta1 : ta ≠ 1) (htb0 : tb ≠ 0) (htb1 : tb ≠ 1)
    (ha' : a' - o = ta • (a - o)) (hb' : b' - o = tb • (b - o))
    (hline : line[ℝ, o, a] ≠ line[ℝ, o, b])
    (hq1 : q ∈ line[ℝ, a, b]) (hq2 : q ∈ line[ℝ, a', b']) :
    let ca := (ta - 1) / ta
    let cb := (tb - 1) / tb
    ca ≠ 0 ∧ cb ≠ 0 ∧ ca ≠ cb ∧
      (ca⁻¹ - cb⁻¹) • (q - o) = ca⁻¹ • (a - o) - cb⁻¹ • (b - o) := by
  intro ca cb
  have hca : ca ≠ 0 := div_ne_zero (sub_ne_zero.mpr hta1) hta0
  have hcb : cb ≠ 0 := div_ne_zero (sub_ne_zero.mpr htb1) htb0
  obtain ⟨s, hs⟩ := mem_line_iff_exists.mp hq1
  obtain ⟨u, hu⟩ := mem_line_iff_exists.mp hq2
  have hr1 : q - o = (1 - s) • (a - o) + s • (b - o) := by
    rw [hs]; module
  have hr2 : q - o = ((1 - u) * ta) • (a - o) + (u * tb) • (b - o) := by
    have hq' : q - o = (1 - u) • (a' - o) + u • (b' - o) := by
      rw [hu]; module
    rw [hq', ha', hb', smul_smul, smul_smul]
  have hdiff : ((1 - s) - (1 - u) * ta) • (a - o) + (s - u * tb) • (b - o) = 0 := by
    have := sub_eq_zero.mpr (hr1.symm.trans hr2)
    rw [← this]; module
  have ⟨heq1, heq2⟩ := indep_of_line_ne ha hb hline _ _ hdiff
  have h1s : 1 - s = (1 - u) * ta := sub_eq_zero.mp heq1
  have hs_eq : s = u * tb := sub_eq_zero.mp heq2
  have hlin : (1 - s) * ca + s * cb = 0 := by
    have hadd : (1 - u) * ta + u * tb = 1 := by linarith [h1s, hs_eq]
    rw [h1s, hs_eq]
    simp only [ca, cb]
    field_simp [hta0, htb0]
    linarith [hadd]
  have hne_c : ca ≠ cb := by
    intro hce
    rw [← hce] at hlin
    have : ca = 0 := by linarith
    exact hca this
  have hcoef1 : (ca⁻¹ - cb⁻¹) * (1 - s) = ca⁻¹ := by
    have h1 : (cb - ca) * (1 - s) = cb := by linarith
    have h2 : ca⁻¹ - cb⁻¹ = (cb - ca) / (ca * cb) := by field_simp [hca, hcb]
    rw [h2]
    field_simp [hca, hcb]
    linarith
  have hcoef2 : (ca⁻¹ - cb⁻¹) * s = -cb⁻¹ := by
    have h1 : (cb - ca) * s = -ca := by linarith
    have h2 : ca⁻¹ - cb⁻¹ = (cb - ca) / (ca * cb) := by field_simp [hca, hcb]
    rw [h2]
    field_simp [hca, hcb]
    linarith
  refine ⟨hca, hcb, hne_c, ?_⟩
  rw [hr1, smul_add, smul_smul, smul_smul, hcoef1, hcoef2, neg_smul, ← sub_eq_add_neg]

private lemma desargues_part1 :
    ∀ (o a₁ a₂ a₃ b₁ b₂ b₃ q₁₂ q₁₃ q₂₃ : ℝ²),
      a₁ ≠ o → a₂ ≠ o → a₃ ≠ o →
      b₁ ≠ o → b₂ ≠ o → b₃ ≠ o →
      a₁ ≠ b₁ → a₂ ≠ b₂ → a₃ ≠ b₃ →
      b₁ ∈ line[ℝ, o, a₁] → b₂ ∈ line[ℝ, o, a₂] → b₃ ∈ line[ℝ, o, a₃] →
      line[ℝ, o, a₁] ≠ line[ℝ, o, a₂] →
      line[ℝ, o, a₁] ≠ line[ℝ, o, a₃] →
      line[ℝ, o, a₂] ≠ line[ℝ, o, a₃] →
      q₁₂ ∈ line[ℝ, a₁, a₂] → q₁₂ ∈ line[ℝ, b₁, b₂] →
      q₁₃ ∈ line[ℝ, a₁, a₃] → q₁₃ ∈ line[ℝ, b₁, b₃] →
      q₂₃ ∈ line[ℝ, a₂, a₃] → q₂₃ ∈ line[ℝ, b₂, b₃] →
      Collinear ℝ ({q₁₂, q₁₃, q₂₃} : Set ℝ²) := by
  intro o a₁ a₂ a₃ b₁ b₂ b₃ q₁₂ q₁₃ q₂₃ ha₁ ha₂ ha₃ hb₁ hb₂ hb₃ hab₁ hab₂ hab₃
    hbl₁ hbl₂ hbl₃ hl₁₂ hl₁₃ hl₂₃ hq₁₂a hq₁₂b hq₁₃a hq₁₃b hq₂₃a hq₂₃b
  obtain ⟨t₁, ht₁⟩ := mem_line_iff_exists.mp hbl₁
  obtain ⟨t₂, ht₂⟩ := mem_line_iff_exists.mp hbl₂
  obtain ⟨t₃, ht₃⟩ := mem_line_iff_exists.mp hbl₃
  have hb₁' : b₁ - o = t₁ • (a₁ - o) := by rw [ht₁]; abel
  have hb₂' : b₂ - o = t₂ • (a₂ - o) := by rw [ht₂]; abel
  have hb₃' : b₃ - o = t₃ • (a₃ - o) := by rw [ht₃]; abel
  have ht₁0 : t₁ ≠ 0 := fun h => hb₁ (by rw [ht₁, h, zero_smul, add_zero])
  have ht₂0 : t₂ ≠ 0 := fun h => hb₂ (by rw [ht₂, h, zero_smul, add_zero])
  have ht₃0 : t₃ ≠ 0 := fun h => hb₃ (by rw [ht₃, h, zero_smul, add_zero])
  have ht₁1 : t₁ ≠ 1 := fun h => hab₁ (by rw [ht₁, h, one_smul]; abel)
  have ht₂1 : t₂ ≠ 1 := fun h => hab₂ (by rw [ht₂, h, one_smul]; abel)
  have ht₃1 : t₃ ≠ 1 := fun h => hab₃ (by rw [ht₃, h, one_smul]; abel)
  have ⟨hc₁, hc₂, hc₁₂, he₁₂⟩ :=
    desargues_edge ha₁ ha₂ ht₁0 ht₁1 ht₂0 ht₂1 hb₁' hb₂' hl₁₂ hq₁₂a hq₁₂b
  have ⟨_, hc₃, hc₁₃, he₁₃⟩ :=
    desargues_edge ha₁ ha₃ ht₁0 ht₁1 ht₃0 ht₃1 hb₁' hb₃' hl₁₃ hq₁₃a hq₁₃b
  have ⟨_, _, hc₂₃, he₂₃⟩ :=
    desargues_edge ha₂ ha₃ ht₂0 ht₂1 ht₃0 ht₃1 hb₂' hb₃' hl₂₃ hq₂₃a hq₂₃b
  set c₁ := (t₁ - 1) / t₁
  set c₂ := (t₂ - 1) / t₂
  set c₃ := (t₃ - 1) / t₃
  set l₁₂ := c₁⁻¹ - c₂⁻¹
  set l₂₃ := c₂⁻¹ - c₃⁻¹
  set l₁₃ := c₁⁻¹ - c₃⁻¹
  have hl₁₃_ne : l₁₃ ≠ 0 := by
    intro h0
    have : c₁⁻¹ = c₃⁻¹ := sub_eq_zero.mp h0
    exact hc₁₃ (inv_injective this)
  have hsum : l₁₂ • (q₁₂ - o) + l₂₃ • (q₂₃ - o) = l₁₃ • (q₁₃ - o) := by
    rw [he₁₂, he₂₃, he₁₃]
    abel
  have hq₁₃_mem : q₁₃ ∈ line[ℝ, q₁₂, q₂₃] := by
    rw [mem_line_iff_exists]
    refine ⟨l₂₃ / l₁₃, ?_⟩
    have hdiv := congrArg (fun v => l₁₃⁻¹ • v) hsum.symm
    rw [smul_smul, inv_mul_cancel₀ hl₁₃_ne, one_smul, smul_add, smul_smul, smul_smul] at hdiv
    have hcoef : l₁₃⁻¹ * l₁₂ = 1 - l₂₃ / l₁₃ := by
      have : l₁₂ + l₂₃ = l₁₃ := by simp only [l₁₂, l₂₃, l₁₃]; ring
      field_simp [hl₁₃_ne]
      linarith
    have hdiv2 : l₁₃⁻¹ * l₂₃ = l₂₃ / l₁₃ := by rw [div_eq_inv_mul]
    rw [hcoef, hdiv2] at hdiv
    have hq : q₁₃ = o + (q₁₃ - o) := by abel
    rw [hq, hdiv]
    module
  rw [collinear_iff_of_mem (Set.mem_insert q₁₂ _)]
  refine ⟨q₂₃ - q₁₂, ?_⟩
  rintro x (rfl | rfl | rfl)
  · exact ⟨0, by simp⟩
  · obtain ⟨t, ht⟩ := mem_line_iff_exists.mp hq₁₃_mem
    exact ⟨t, by rw [ht, vadd_eq_add, add_comm]⟩
  · exact ⟨1, by simp⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R36.H1 := by
  refine ⟨desargues_part1, ?_⟩
  intro S o L₁ L₂ L₃ hL₁ hL₂ hL₃ h12 h13 h23 ho₁ ho₂ ho₃
    a₁ a₂ a₃ b₁ b₂ b₃ q₁₂ q₁₃ q₂₃ ha₁L hb₁L ha₂L hb₂L ha₃L hb₃L
    ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ hab₁ hab₂ hab₃ hq₁₂a hq₁₂b hq₁₃a hq₁₃b hq₂₃a hq₂₃b
  have heq : ∀ L : AffineSubspace ℝ ℝ², L ∈ linesWithPointsFor 4 (S : Set ℝ²) →
      ∀ a : ℝ², o ∈ L → a ∈ L → a ≠ o → line[ℝ, o, a] = L := by
    intro L hL a hoL haL hne
    rcases hL with ⟨⟨p, _, q, _, _, rfl⟩, _⟩
    exact line_eq_of_mem_mem hoL haL hne
  have e₁ : line[ℝ, o, a₁] = L₁ := heq L₁ hL₁ a₁ ho₁ ha₁L ha₁
  have e₂ : line[ℝ, o, a₂] = L₂ := heq L₂ hL₂ a₂ ho₂ ha₂L ha₂
  have e₃ : line[ℝ, o, a₃] = L₃ := heq L₃ hL₃ a₃ ho₃ ha₃L ha₃
  exact desargues_part1 o a₁ a₂ a₃ b₁ b₂ b₃ q₁₂ q₁₃ q₂₃
    ha₁ ha₂ ha₃ hb₁ hb₂ hb₃ hab₁ hab₂ hab₃
    (e₁ ▸ hb₁L) (e₂ ▸ hb₂L) (e₃ ▸ hb₃L)
    (by rw [e₁, e₂]; exact h12) (by rw [e₁, e₃]; exact h13) (by rw [e₂, e₃]; exact h23)
    hq₁₂a hq₁₂b hq₁₃a hq₁₃b hq₂₃a hq₂₃b
