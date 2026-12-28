import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! Count the subsets that retain each crossing edge and each reserve edge. -/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G
  dsimp only
  intro hfail A B hAB hA _ _
  let n := Fintype.card V
  let b := B.card
  let m := n / 2 - A.card
  let t := n ^ 2 / 50 + 1
  let E (S : Finset V) := (G.induce (S : Set V)).edgeSet.ncard
  let R := B.powersetCard m
  let w (i : ℕ) := if i ≤ m then (b - i).choose (m - i) else 0
  let W (x y : V) : ℕ := if G.Adj x y then 1 else 0
  let C (X Y : Finset V) := ∑ x ∈ X, ∑ y ∈ Y, W x y
  have hcomm (X Y : Finset V) : C X Y = C Y X := by
    dsimp only [C]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [W, G.adj_comm x y]
  have htwo (X : Finset V) : 2 * E X = C X X := by
    simpa only [E, C, W, Finset.card_filter] using two_mul_induce_edgeSet_ncard G X
  have hunion (X Y : Finset V) (hd : Disjoint X Y) : E (X ∪ Y) = E X + C X Y + E Y := by
    have h := htwo (X ∪ Y)
    have hsplit : C (X ∪ Y) (X ∪ Y) = C X X + C X Y + (C Y X + C Y Y) := by
      simp only [C, Finset.sum_union hd, Finset.sum_add_distrib]
    rw [hsplit, hcomm Y X, ← htwo X, ← htwo Y] at h
    omega
  have hrestrict (S : Finset V) (hS : S ⊆ B) (f : V → ℕ) :
      (∑ x ∈ S, f x) = ∑ x ∈ B, if x ∈ S then f x else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]

  have hfreq (P : Finset V) (hP : P ⊆ B) (c : ℕ) :
      (∑ U ∈ R, if P ⊆ U then c else 0) = w P.card * c := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    by_cases hm : P.card ≤ m
    · simp only [w, hm, if_true]
      rw [show R = B.powersetCard m from rfl, Finset.card_filter_powersetCard_subset P B m hP hm]
      rfl
    · have hzero : R.filter (P ⊆ ·) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro U hU hPU
        exact hm ((Finset.card_le_card hPU).trans_eq (Finset.mem_powersetCard.mp hU).2)
      simp [hzero, w, hm]
  have hmix : (∑ U ∈ R, C A U) = w 1 * C A B := by
    have hstep (U : Finset V) (hU : U ∈ R) :
        C A U = ∑ x ∈ A, ∑ y ∈ B, if ({y} : Finset V) ⊆ U then W x y else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simpa only [Finset.singleton_subset_iff] using
        hrestrict U (Finset.mem_powersetCard.mp hU).1 (W x)
    conv_rhs => unfold C
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    simpa only [Finset.card_singleton] using
      hfreq {y} (Finset.singleton_subset_iff.mpr hy) (W x y)
  have hinternal : (∑ U ∈ R, C U U) = w 2 * C B B := by
    have hstep (U : Finset V) (hU : U ∈ R) :
        C U U = ∑ x ∈ B, ∑ y ∈ B, if ({x, y} : Finset V) ⊆ U then W x y else 0 := by
      have hUB := (Finset.mem_powersetCard.mp hU).1
      change (∑ x ∈ U, ∑ y ∈ U, W x y) = _
      rw [hrestrict U hUB]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ U
      · simp only [hx, if_true, Finset.insert_subset_iff, Finset.singleton_subset_iff, true_and]
        exact hrestrict U hUB (W x)
      · simp [hx, Finset.insert_subset_iff]
    conv_rhs => unfold C
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    by_cases hxy : x = y
    · subst y
      simp [W]
    · have hP : ({x, y} : Finset V) ⊆ B :=
        Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩
      simpa only [Finset.card_pair hxy] using hfreq {x, y} hP (W x y)

  have hreserve : (∑ U ∈ R, E U) = w 2 * E B := by
    have h := hinternal
    rw [← htwo B] at h
    have hstep : (∑ U ∈ R, C U U) = ∑ U ∈ R, 2 * E U :=
      Finset.sum_congr rfl fun U _ => (htwo U).symm
    rw [hstep, ← Finset.mul_sum, mul_left_comm (w 2) 2 (E B)] at h
    omega

  have hpoint (U : Finset V) (hU : U ∈ R) : t - E A ≤ C A U + E U := by
    obtain ⟨hUB, hcard⟩ := Finset.mem_powersetCard.mp hU
    have hd := hAB.mono_right hUB
    have hhalf : n ≤ 2 * ((↑(A ∪ U) : Set V)).ncard + 1 := by
      rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hd, hcard]
      dsimp only [n, m] at *
      omega
    have hedge := hfail _ hhalf
    change n ^ 2 < 50 * E (A ∪ U) at hedge
    rw [hunion A U hd] at hedge
    dsimp only [t]
    omega
  have hsum : (∑ _ ∈ R, (t - E A)) ≤ ∑ U ∈ R, (C A U + E U) :=
    Finset.sum_le_sum hpoint
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.sum_add_distrib,
    hmix, hreserve] at hsum
  have hcross : E (A ∪ B) - E A - E B = C A B := by rw [hunion A B hAB]; omega
  rw [← Finset.coe_union]
  change b.choose m * (t - E A) ≤ w 1 * (E (A ∪ B) - E A - E B) + w 2 * E B
  rw [hcross]
  exact hsum
