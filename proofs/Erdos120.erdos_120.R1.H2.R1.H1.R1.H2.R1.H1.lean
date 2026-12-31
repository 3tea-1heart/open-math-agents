import OMAReductions.R_Erdos120_erdos_120_R1_H2_R1_H1_R1_H2_R1

-- Proof Erdos120.erdos_120.R1.H2.R1.H1.R1.H2.R1.H1:
-- Take a l = 1 + (k l : ℝ) / M and b l = (r l : ℤ) for (k l, r l) ∈ Fin M × Fin M.
-- For each grid point (j, x) with M ≤ |j| ≤ B*M and 0 ≤ x ≤ M, the map
--   (k, r) ↦ (⌊(1 + k/M) * j⌋, ⌊(1 + k/M) * x⌋ + r)
-- is injective, so at most |E| choices hit E.
-- A union bound over the at most (2*B*M + 1) * (M + 1) grid points gives fewer than
-- (M * M)^L bad L-tuples, leaving a valid choice.
-- Agent: Antigravity
-- Model: Gemini

namespace OMA.P_Erdos120_erdos_120_R1_H2_R1_H1_R1_H2_R1_H1

open Finset OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R1_H2_R1

private lemma floor_mul_strict_inj {M : ℕ} (hM : 0 < M) {j : ℤ} (hj : (M : ℝ) ≤ |(j : ℝ)|)
    {k₁ k₂ : Fin M} (heq : ⌊(1 + (k₁ : ℝ) / M) * j⌋ = ⌊(1 + (k₂ : ℝ) / M) * j⌋) :
    k₁ = k₂ := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hdiff : |(1 + (k₁ : ℝ) / M) * j - (1 + (k₂ : ℝ) / M) * j| < 1 := by
    have h1 := Int.floor_le ((1 + (k₁ : ℝ) / M) * j)
    have h2 := Int.lt_floor_add_one ((1 + (k₁ : ℝ) / M) * j)
    have h3 := Int.floor_le ((1 + (k₂ : ℝ) / M) * j)
    have h4 := Int.lt_floor_add_one ((1 + (k₂ : ℝ) / M) * j)
    rw [heq] at h1 h2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hfact : |(1 + (k₁ : ℝ) / M) * j - (1 + (k₂ : ℝ) / M) * j| =
      |((k₁ : ℝ) - (k₂ : ℝ))| * (|(j : ℝ)| / M) := by
    have : (1 + (k₁ : ℝ) / M) * j - (1 + (k₂ : ℝ) / M) * j =
        ((k₁ : ℝ) - (k₂ : ℝ)) * ((j : ℝ) / M) := by ring
    rw [this, abs_mul, abs_div, abs_of_pos hM']
  have hge1 : 1 ≤ |(j : ℝ)| / M := (one_le_div hM').mpr hj
  have hlt1 : |((k₁ : ℝ) - (k₂ : ℝ))| < 1 := by
    rw [hfact] at hdiff
    nlinarith [abs_nonneg ((k₁ : ℝ) - (k₂ : ℝ))]
  have hnat : k₁.val = k₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : (1 : ℝ) ≤ (k₂ : ℝ) - (k₁ : ℝ) := by
        have h1 : (k₁.val : ℝ) + 1 ≤ (k₂.val : ℝ) := by exact_mod_cast h
        linarith
      have := abs_lt.mp hlt1
      linarith
    · have : (1 : ℝ) ≤ (k₁ : ℝ) - (k₂ : ℝ) := by
        have h1 : (k₂.val : ℝ) + 1 ≤ (k₁.val : ℝ) := by exact_mod_cast h
        linarith
      have := abs_lt.mp hlt1
      linarith
  exact Fin.ext hnat

private lemma map_inj {M : ℕ} (hM : 0 < M) {j x : ℤ} (hj : (M : ℝ) ≤ |(j : ℝ)|) :
    Function.Injective (fun p : Fin M × Fin M =>
      (⌊(1 + (p.1 : ℝ) / M) * j⌋, ⌊(1 + (p.1 : ℝ) / M) * x⌋ + (p.2 : ℤ))) := by
  intro p₁ p₂ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have hk : p₁.1 = p₂.1 := floor_mul_strict_inj hM hj h1
  have hr : (p₁.2 : ℤ) = (p₂.2 : ℤ) := by
    dsimp only at h2
    rw [hk] at h2
    omega
  exact Prod.ext hk (Fin.ext (by exact_mod_cast hr))

private lemma card_bad_pairs {M : ℕ} (hM : 0 < M) {j x : ℤ} (hj : (M : ℝ) ≤ |(j : ℝ)|)
    (E : Finset (ℤ × ℤ)) :
    (Finset.univ.filter fun p : Fin M × Fin M =>
      (⌊(1 + (p.1 : ℝ) / M) * j⌋, ⌊(1 + (p.1 : ℝ) / M) * x⌋ + (p.2 : ℤ)) ∈ E).card ≤ E.card := by
  let f : Fin M × Fin M → ℤ × ℤ :=
    fun p => (⌊(1 + (p.1 : ℝ) / M) * j⌋, ⌊(1 + (p.1 : ℝ) / M) * x⌋ + (p.2 : ℤ))
  have hinj := map_inj (x := x) hM hj
  calc (Finset.univ.filter fun p => f p ∈ E).card
      = ((Finset.univ.filter fun p => f p ∈ E).image f).card := (card_image_of_injective _ hinj).symm
    _ ≤ E.card := card_le_card fun z hz => by
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
        exact (mem_filter.mp hp).2

end OMA.P_Erdos120_erdos_120_R1_H2_R1_H1_R1_H2_R1_H1

open Finset OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R1_H2_R1 OMA.P_Erdos120_erdos_120_R1_H2_R1_H1_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro B M L E hM hcount
  let f (j x : ℤ) (p : Fin M × Fin M) : ℤ × ℤ :=
    (⌊(1 + (p.1 : ℝ) / M) * j⌋, ⌊(1 + (p.1 : ℝ) / M) * x⌋ + (p.2 : ℤ))
  let G : Finset (ℤ × ℤ) :=
    (Icc (-(B * M : ℤ)) (B * M : ℤ)) ×ˢ (Icc (0 : ℤ) (M : ℤ))
  have hGcard : G.card = (2 * B * M + 1) * (M + 1) := by
    simp only [G, card_product]
    rw [Int.card_Icc, Int.card_Icc]
    have h1 : (B * M : ℤ) + 1 - -(B * M : ℤ) = (2 * B * M + 1 : ℕ) := by push_cast; ring
    have h2 : (M : ℤ) + 1 - 0 = (M + 1 : ℕ) := by push_cast; ring
    rw [h1, h2]
    norm_cast
  let bad (q : ℤ × ℤ) : Finset (Fin L → Fin M × Fin M) :=
    Finset.univ.filter fun c => ∀ l : Fin L, f q.1 q.2 (c l) ∈ E
  have hbad_le : ∀ q ∈ G, (M : ℝ) ≤ |(q.1 : ℝ)| → (bad q).card ≤ E.card ^ L := by
    intro q _ hq
    let S := Finset.univ.filter fun p : Fin M × Fin M => f q.1 q.2 p ∈ E
    have hS : S.card ≤ E.card := card_bad_pairs hM hq E
    have hcard_pi : (bad q).card = S.card ^ L := by
      have heq : bad q = Fintype.piFinset (fun _ : Fin L => S) := by
        ext c
        simp [bad, S, Fintype.mem_piFinset]
      rw [heq, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    rw [hcard_pi]
    exact Nat.pow_le_pow_left hS L
  let G' := G.filter fun q => (M : ℝ) ≤ |(q.1 : ℝ)|
  let allBad : Finset (Fin L → Fin M × Fin M) := G'.biUnion bad
  have hallBad_lt : allBad.card < (Finset.univ : Finset (Fin L → Fin M × Fin M)).card := by
    calc allBad.card
        ≤ ∑ q ∈ G', (bad q).card := card_biUnion_le
      _ ≤ ∑ _q ∈ G', E.card ^ L := sum_le_sum fun q hq => hbad_le q (mem_filter.mp hq).1 (mem_filter.mp hq).2
      _ = G'.card * E.card ^ L := by rw [sum_const, smul_eq_mul]
      _ ≤ G.card * E.card ^ L := Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
      _ = (2 * B * M + 1) * (M + 1) * E.card ^ L := by rw [hGcard]
      _ < (M * M) ^ L := hcount
      _ = (Finset.univ : Finset (Fin L → Fin M × Fin M)).card := by
          simp [card_univ, Fintype.card_prod]
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hallBad_lt
  refine ⟨fun l => 1 + ((c l).1 : ℝ) / M, fun l => ((c l).2 : ℤ), ?_, ?_⟩
  · intro l
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hk0 : (0 : ℝ) ≤ ((c l).1 : ℝ) := by positivity
    have hkM : ((c l).1 : ℝ) ≤ M := by exact_mod_cast (c l).1.isLt.le
    exact ⟨by linarith [div_nonneg hk0 hM'.le], by linarith [(div_le_one hM').mpr hkM]⟩
  · intro j x hj hj' hx hx'
    have hj_mem : j ∈ Icc (-(B * M : ℤ)) (B * M : ℤ) := by
      have hab := abs_le.mp hj'
      rw [mem_Icc]
      exact ⟨by exact_mod_cast hab.1, by exact_mod_cast hab.2⟩
    have hx_mem : x ∈ Icc (0 : ℤ) (M : ℤ) := by
      rw [mem_Icc]
      exact ⟨by exact_mod_cast hx, by exact_mod_cast hx'⟩
    have hq_mem : (j, x) ∈ G' :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hj_mem, hx_mem⟩, hj⟩
    have hnot : c ∉ bad (j, x) := fun h => hc (mem_biUnion.mpr ⟨(j, x), hq_mem, h⟩)
    simp only [bad, mem_filter, mem_univ, true_and, not_forall] at hnot
    obtain ⟨l, hl⟩ := hnot
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have ha1 : 1 ≤ 1 + ((c l).1 : ℝ) / M := by
      have : (0 : ℝ) ≤ ((c l).1 : ℝ) / M := div_nonneg (by positivity) hM'.le
      linarith
    have ha2 : 1 + ((c l).1 : ℝ) / M ≤ 2 := by
      have : ((c l).1 : ℝ) / M ≤ 1 := (div_le_one hM').mpr (by exact_mod_cast (c l).1.isLt.le)
      linarith
    have hband := floor_band (m := M) (n := 2 * B * M)
      (z := (1 + ((c l).1 : ℝ) / M) * j)
      (by rw [abs_mul, abs_of_pos (by linarith)]; nlinarith [abs_nonneg (j : ℝ)])
      (by rw [abs_mul, abs_of_pos (by linarith)]; push_cast; nlinarith [abs_nonneg (j : ℝ)])
    refine ⟨l, hband.1, by have := hband.2; push_cast at this; linarith, ?_, ?_, hl⟩
    · have hfl : (0 : ℝ) ≤ (⌊(1 + ((c l).1 : ℝ) / M) * x⌋ : ℝ) := by
        have : (0 : ℤ) ≤ ⌊(1 + ((c l).1 : ℝ) / M) * x⌋ := Int.floor_nonneg.mpr (by positivity)
        exact_mod_cast this
      have hb0 : (0 : ℝ) ≤ (((c l).2 : ℤ) : ℝ) := by positivity
      push_cast; linarith
    · have hfu : (⌊(1 + ((c l).1 : ℝ) / M) * x⌋ : ℝ) ≤ 2 * (M : ℝ) :=
        (Int.floor_le _).trans (by nlinarith)
      have hbM : (((c l).2 : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (c l).2.isLt.le
      have hcast : (((⌊(1 + ((c l).1 : ℝ) / M) * x⌋ + ((c l).2 : ℤ)) : ℤ) : ℝ) =
          (⌊(1 + ((c l).1 : ℝ) / M) * x⌋ : ℝ) + (((c l).2 : ℤ) : ℝ) := by push_cast; rfl
      linarith
