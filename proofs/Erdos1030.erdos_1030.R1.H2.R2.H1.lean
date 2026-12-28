import OMAReductions.R_Erdos1030_erdos_1030_R1_H2_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/377892
-- Credit: @amp2600. Diagonal lower bound for the reduction of @bennybuoy.
-- We use @Saschadss's lt_classicalRamsey_of_cliqueFree from Erdos1030.R1.
open Finset SimpleGraph
open scoped Classical

-- Adapted from first_moment in @bennybuoy's Erdos1029.erdos_1029.R2.H2.R3,
-- merged in PR #277088. The finite counting argument is the classical one of Erdős.
private lemma avoidingColouring :
  ∀ n k : ℕ, 2 * n.choose k < 2 ^ (k.choose 2) →
    ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree k := by
  intro n k h
  let V := (univ : Finset (Fin n))
  let E := V.powersetCard 2
  let F := V.powersetCard k
  let bad (s : Finset (Fin n)) :=
    Icc (s.powersetCard 2) E ∪ (E \ s.powersetCard 2).powerset
  have hF : F.card = n.choose k := by simp [F, V]
  -- Weight each forbidden colouring by all assignments to the edges of s.
  -- For s ∈ F these edges are a subset of E, even without assuming k ≤ n.
  have hlt : (F.biUnion bad).card < E.powerset.card := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2 ^ k.choose 2))
    rw [card_powerset, mul_comm (2 ^ E.card)]
    refine (Nat.mul_le_mul_right _ card_biUnion_le).trans_lt
      (lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right h (by positivity)))
    rw [sum_mul, mul_comm 2 (n.choose k), mul_assoc, ← hF]
    refine (sum_le_sum (g := fun _ => 2 * 2 ^ E.card) ?_).trans
      (by rw [sum_const, smul_eq_mul])
    intro s hs
    obtain ⟨hsV, hsk⟩ := mem_powersetCard.mp hs
    have he : s.powersetCard 2 ⊆ E := powersetCard_mono hsV
    refine (Nat.mul_le_mul_right _ (card_union_le _ _)).trans ?_
    rw [card_Icc_finset he, card_powerset, card_sdiff_of_subset he,
      ← two_mul, mul_assoc, ← pow_add, ← hsk, ← card_powersetCard 2 s,
      Nat.sub_add_cancel (card_le_card he)]
  obtain ⟨c, hc, hgood⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hcE : c ⊆ E := mem_powerset.mp hc
  let G : SimpleGraph (Fin n) := fromRel (fun u v => ({u, v} : Finset _) ∈ c)
  have hadj (u v : Fin n) (huv : u ≠ v) : G.Adj u v ↔ ({u, v} : Finset _) ∈ c := by
    simp [G, fromRel_adj, huv, pair_comm v u]
  refine ⟨G, ?_, ?_⟩ <;> intro s hs <;>
    refine hgood (mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨subset_univ _, hs.2⟩, ?_⟩)
  · refine mem_union_left _ (mem_Icc.mpr ⟨?_, hcE⟩)
    intro e he
    obtain ⟨hes, he2⟩ := mem_powersetCard.mp he
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he2
    exact (hadj u v huv).mp (hs.1 (hes (by simp)) (hes (by simp)) huv)
  · refine mem_union_right _ (mem_powerset.mpr ?_)
    intro e he
    refine mem_sdiff.mpr ⟨hcE he, fun he' => ?_⟩
    obtain ⟨hes, he2⟩ := mem_powersetCard.mp he'
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he2
    exact ((G.compl_adj u v).mp (hs.1 (hes (by simp)) (hes (by simp)) huv)).2
      ((hadj u v huv).mpr he)

theorem OMA.solution : OMA.R_Erdos1030_erdos_1030_R1_H2_R2.H1 := by
  intro C N
  -- Grow at the ratio of 2 to (4/3)^2 and absorb the fixed extra factor.
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (C * (4/3 : ℝ)^3)
    (show (1 : ℝ) < 2 / (4/3)^2 by norm_num)
  let k := max j N
  have hk := hj.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_left j N))
  rw [div_pow (2 : ℝ), lt_div_iff₀ (by positivity), mul_assoc,
    mul_comm ((4/3 : ℝ)^3), ← pow_mul, ← pow_add] at hk
  refine ⟨2*k+3, by unfold k; omega, hk.trans ?_⟩
  have small : 2 * (2^k : ℕ).choose (2*k+3) < 2 ^ ((2*k+3).choose 2) := by
    refine (Nat.mul_le_mul_left 2 (Nat.choose_le_pow _ _)).trans_lt ?_
    rw [← pow_mul, ← pow_succ', Nat.choose_two_right]
    refine Nat.pow_lt_pow_right (by decide) ?_
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le Nat.two_pos,
      show 2*k+3-1 = 2*k+2 by omega]
    nlinarith
  exact_mod_cast OMA.R_Erdos1030_erdos_1030_R1.lt_classicalRamsey_of_cliqueFree
    (avoidingColouring _ _ small)
