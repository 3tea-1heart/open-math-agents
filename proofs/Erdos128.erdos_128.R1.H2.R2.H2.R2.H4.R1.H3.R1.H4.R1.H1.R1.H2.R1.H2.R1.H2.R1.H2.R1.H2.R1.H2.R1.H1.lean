import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count samples containing both endpoints of each edge. -/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (two_mul_induce_edgeSet_ncard)

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G
  dsimp only
  intro hfail f k hsize
  let n := Fintype.card V
  let t := n ^ 2 / 50 + 1
  let B (i : Fin 4) := Finset.univ.filter (fun x => f x = i)
  let w (i : Fin 4) (s : ℕ) := if s ≤ k i then ((B i).card - s).choose (k i - s) else 0
  let F (i : Fin 4) := (B i).powersetCard (k i)
  let Q := Fintype.piFinset F
  let T (U : Fin 4 → Finset V) := Finset.univ.biUnion U

  have hclass (i : Fin 4) (x : V) : x ∈ B i ↔ f x = i := by
    simp [B]
  have hsub (U : Fin 4 → Finset V) (hU : U ∈ Q) (i : Fin 4) : U i ⊆ B i :=
    (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hU i)).1
  have hmem (U : Fin 4 → Finset V) (hU : U ∈ Q) (x : V) :
      x ∈ T U ↔ x ∈ U (f x) := by
    constructor
    · intro hx
      obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
      rwa [(hclass i x).mp (hsub U hU i hxi)]
    · intro hx
      exact Finset.mem_biUnion.mpr ⟨f x, Finset.mem_univ _, hx⟩
  have hcard (U : Fin 4 → Finset V) (hU : U ∈ Q) : (T U).card = ∑ i, k i := by
    have hd : (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint U := by
      intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro x hxi hxj
      exact hij (((hclass i x).mp (hsub U hU i hxi)).symm.trans
        ((hclass j x).mp (hsub U hU j hxj)))
    rw [show (T U).card = ∑ i, (U i).card from Finset.card_biUnion hd]
    exact Finset.sum_congr rfl fun i _ =>
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hU i)).2

  have hcount (i : Fin 4) (P : Finset V) (hP : P ⊆ B i) :
      ((F i).filter (P ⊆ ·)).card = w i P.card := by
    by_cases hk : P.card ≤ k i
    · simpa only [F, w, hk, if_true] using
        Finset.card_filter_powersetCard_subset P (B i) (k i) hP hk
    · have hempty : (F i).filter (P ⊆ ·) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro U hU hPU
        exact hk ((Finset.card_le_card hPU).trans_eq (Finset.mem_powersetCard.mp hU).2)
      simp [hempty, w, hk]

  have hfreq (P : Finset V) :
      (∑ U ∈ Q, if P ⊆ T U then 1 else 0) = ∏ i, w i ((P ∩ B i).card) := by
    have hfilter : Q.filter (fun U => P ⊆ T U) =
        Fintype.piFinset (fun i => (F i).filter ((P ∩ B i) ⊆ ·)) := by
      ext U
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Q]
      constructor
      · rintro ⟨hU, hPU⟩ i
        refine ⟨hU i, ?_⟩
        intro x hx
        obtain ⟨hxP, hxi⟩ := Finset.mem_inter.mp hx
        have hm := (hmem U (Fintype.mem_piFinset.mpr hU) x).mp (hPU hxP)
        rwa [(hclass i x).mp hxi] at hm
      · intro hU
        have hF : U ∈ Q := Fintype.mem_piFinset.mpr fun i => (hU i).1
        refine ⟨Fintype.mem_piFinset.mp hF, ?_⟩
        intro x hx
        exact (hmem U hF x).mpr ((hU (f x)).2
          (Finset.mem_inter.mpr ⟨hx, (hclass _ _).mpr rfl⟩))
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hfilter, Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun i _ => hcount i (P ∩ B i) Finset.inter_subset_right

  have hQ : Q.card = ∏ i, w i 0 := by
    rw [show Q.card = ∏ i, (F i).card from Fintype.card_piFinset F]
    exact Finset.prod_congr rfl fun i _ => by simp [F, w]
  let E (S : Finset V) := (G.induce (S : Set V)).edgeSet.ncard
  have hpoint (U : Fin 4 → Finset V) (hU : U ∈ Q) : 2 * t ≤ 2 * E (T U) := by
    have hhalf : n ≤ 2 * ((↑(T U) : Set V)).ncard + 1 := by
      simpa only [Set.ncard_coe_finset, hcard U hU] using hsize
    have he : n ^ 2 < 50 * E (T U) := hfail _ hhalf
    dsimp only [t]
    omega

  have hedge (S : Finset V) : 2 * E S =
      ∑ x : V, ∑ y : V, if G.Adj x y then (if ({x, y} : Finset V) ⊆ S then 1 else 0) else 0 := by
    rw [two_mul_induce_edgeSet_ncard G S]
    have hin (x : V) : (S.filter (G.Adj x)).card =
        ∑ y : V, if y ∈ S ∧ G.Adj x y then 1 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      ext y
      simp
    have hout : (∑ x ∈ S, (S.filter (G.Adj x)).card) =
        ∑ x : V, if x ∈ S then (S.filter (G.Adj x)).card else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hout]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ S
    · simp only [hx, if_true, hin, Finset.insert_subset_iff, Finset.singleton_subset_iff, true_and]
      exact Finset.sum_congr rfl fun y _ => by by_cases ha : G.Adj x y <;> simp [ha]
    · simp [hx, Finset.insert_subset_iff]

  have htot : (∑ U ∈ Q, 2 * E (T U)) =
      ∑ x : V, ∑ y : V, if G.Adj x y then ∏ i, w i (({x, y} ∩ B i : Finset V).card) else 0 := by
    simp_rw [hedge]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases ha : G.Adj x y
    · simpa only [ha, if_true] using hfreq ({x, y} : Finset V)
    · simp [ha]

  have hsum := Finset.sum_le_sum (s := Q) hpoint
  simpa only [htot, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hQ,
    mul_comm (∏ i, w i 0) (2 * t)] using hsum
