import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Sum the retained edges over triples of prescribed-size subsets. -/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G
  dsimp only
  intro hfail A B F hAB hAF hBF i j k hsize
  let n := Fintype.card V
  let t := n ^ 2 / 50 + 1
  let E (S : Finset V) := (G.induce (S : Set V)).edgeSet.ncard
  let w (b r i : ℕ) := if i ≤ r then (b - i).choose (r - i) else 0
  let a := w A.card i
  let b := w B.card j
  let c := w F.card k
  let P := A.powersetCard i
  let Q := B.powersetCard j
  let R := F.powersetCard k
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
  have hrestrict (B S : Finset V) (hS : S ⊆ B) (f : V → ℕ) :
      (∑ x ∈ S, f x) = ∑ x ∈ B, if x ∈ S then f x else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]

  have hfreq (B : Finset V) (m : ℕ) (P : Finset V) (hP : P ⊆ B) (c : ℕ) :
      (∑ U ∈ B.powersetCard m, if P ⊆ U then c else 0) = w B.card m P.card * c := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    by_cases hm : P.card ≤ m
    · simp only [w, hm, if_true, Finset.card_filter_powersetCard_subset P B m hP hm]
      rfl
    · have hzero : (B.powersetCard m).filter (P ⊆ ·) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro U hU hPU
        exact hm ((Finset.card_le_card hPU).trans_eq (Finset.mem_powersetCard.mp hU).2)
      simp [hzero, w, hm]
  have hmix (A B : Finset V) (m : ℕ) : (∑ U ∈ B.powersetCard m, C A U) = w B.card m 1 * C A B := by
    have hstep (U : Finset V) (hU : U ∈ B.powersetCard m) :
        C A U = ∑ x ∈ A, ∑ y ∈ B, if ({y} : Finset V) ⊆ U then W x y else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simpa only [Finset.singleton_subset_iff] using
        hrestrict B U (Finset.mem_powersetCard.mp hU).1 (W x)
    conv_rhs => unfold C
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    simpa only [Finset.card_singleton] using
      hfreq B m {y} (Finset.singleton_subset_iff.mpr hy) (W x y)
  have hinternal (B : Finset V) (m : ℕ) : (∑ U ∈ B.powersetCard m, C U U) = w B.card m 2 * C B B := by
    have hstep (U : Finset V) (hU : U ∈ B.powersetCard m) :
        C U U = ∑ x ∈ B, ∑ y ∈ B, if ({x, y} : Finset V) ⊆ U then W x y else 0 := by
      have hUB := (Finset.mem_powersetCard.mp hU).1
      change (∑ x ∈ U, ∑ y ∈ U, W x y) = _
      rw [hrestrict B U hUB]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ U
      · simp only [hx, if_true, Finset.insert_subset_iff, Finset.singleton_subset_iff, true_and]
        exact hrestrict B U hUB (W x)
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
      simpa only [Finset.card_pair hxy] using hfreq B m {x, y} hP (W x y)

  have hreserve (B : Finset V) (m : ℕ) : (∑ U ∈ B.powersetCard m, E U) = w B.card m 2 * E B := by
    have h := hinternal B m
    rw [← htwo B] at h
    have hstep : (∑ U ∈ B.powersetCard m, C U U) = ∑ U ∈ B.powersetCard m, 2 * E U :=
      Finset.sum_congr rfl fun U _ => (htwo U).symm
    rw [hstep, ← Finset.mul_sum, mul_left_comm (w B.card m 2) 2 (E B)] at h
    omega

  have hP : P.card = a 0 := by simp [P, a, w]
  have hQ : Q.card = b 0 := by simp [Q, b, w]
  have hcard (S : Finset V) (q : ℕ) : (S.powersetCard q).card = w S.card q 0 := by
    simp [w]
  have hpair (A B : Finset V) (i j : ℕ) :
      (∑ U ∈ A.powersetCard i, ∑ T ∈ B.powersetCard j, C U T) =
        w A.card i 1 * w B.card j 1 * C A B := by
    simp only [hmix, ← Finset.mul_sum]
    have hout : (∑ U ∈ A.powersetCard i, C U B) = w A.card i 1 * C A B := by
      simp_rw [hcomm _ B]
      exact hmix B A i
    rw [hout]
    ring
  have hcross (A B : Finset V) (hAB : Disjoint A B) :
      (G.induce ((↑A : Set V) ∪ ↑B)).edgeSet.ncard - E A - E B = C A B := by
    rw [← Finset.coe_union, show (G.induce (↑(A ∪ B) : Set V)).edgeSet.ncard =
      E (A ∪ B) from rfl, hunion A B hAB]
    omega
  have hpoint (U T Z : Finset V) (hU : U ∈ P) (hT : T ∈ Q) (hZ : Z ∈ R) :
      t ≤ E U + E T + E Z + C U T + C U Z + C T Z := by
    obtain ⟨hUA, hUcard⟩ := Finset.mem_powersetCard.mp hU
    obtain ⟨hTB, hTcard⟩ := Finset.mem_powersetCard.mp hT
    obtain ⟨hZF, hZcard⟩ := Finset.mem_powersetCard.mp hZ
    have hUT := hAB.mono hUA hTB
    have hUZ := hAF.mono hUA hZF
    have hTZ := hBF.mono hTB hZF
    have hUTZ := Finset.disjoint_union_left.mpr ⟨hUZ, hTZ⟩
    have hhalf : n ≤ 2 * ((↑(U ∪ T ∪ Z) : Set V)).ncard + 1 := by
      rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hUTZ,
        Finset.card_union_of_disjoint hUT, hUcard, hTcard, hZcard, hsize]
      dsimp [n]
      omega
    have hedge := hfail _ hhalf
    change n ^ 2 < 50 * E (U ∪ T ∪ Z) at hedge
    rw [hunion _ _ hUTZ, hunion _ _ hUT,
      show C (U ∪ T) Z = C U Z + C T Z from Finset.sum_union hUT] at hedge
    dsimp only [t]
    omega
  have hsum : (∑ _ ∈ P, ∑ _ ∈ Q, ∑ _ ∈ R, t) ≤
      ∑ U ∈ P, ∑ T ∈ Q, ∑ Z ∈ R, (E U + E T + E Z + C U T + C U Z + C T Z) :=
    Finset.sum_le_sum fun U hU =>
      Finset.sum_le_sum fun T hT => Finset.sum_le_sum fun Z hZ => hpoint U T Z hU hT hZ
  have hP : P.card = a 0 := hcard A i
  have hQ : Q.card = b 0 := hcard B j
  have hR : R.card = c 0 := hcard F k
  have hEA : (∑ U ∈ P, ∑ _ ∈ Q, ∑ _ ∈ R, E U) = a 2 * b 0 * c 0 * E A := by
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hR, hQ, ← Finset.mul_sum]
    rw [show (∑ U ∈ P, E U) = a 2 * E A from hreserve A i]
    ring
  have hEB : (∑ _ ∈ P, ∑ T ∈ Q, ∑ _ ∈ R, E T) = a 0 * b 2 * c 0 * E B := by
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hP, hR, ← Finset.mul_sum]
    rw [show (∑ T ∈ Q, E T) = b 2 * E B from hreserve B j]
    ring
  have hEF : (∑ _ ∈ P, ∑ _ ∈ Q, ∑ Z ∈ R, E Z) = a 0 * b 0 * c 2 * E F := by
    rw [show (∑ Z ∈ R, E Z) = c 2 * E F from hreserve F k]
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hP, hQ]
    ring
  have hCAB : (∑ U ∈ P, ∑ T ∈ Q, ∑ _ ∈ R, C U T) = a 1 * b 1 * c 0 * C A B := by
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hR, ← Finset.mul_sum]
    rw [show (∑ U ∈ P, ∑ T ∈ Q, C U T) = a 1 * b 1 * C A B from hpair A B i j]
    ring
  have hCAF : (∑ U ∈ P, ∑ _ ∈ Q, ∑ Z ∈ R, C U Z) = a 1 * b 0 * c 1 * C A F := by
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hQ, ← Finset.mul_sum]
    rw [show (∑ U ∈ P, ∑ Z ∈ R, C U Z) = a 1 * c 1 * C A F from hpair A F i k]
    ring
  have hCBF : (∑ _ ∈ P, ∑ T ∈ Q, ∑ Z ∈ R, C T Z) = a 0 * b 1 * c 1 * C B F := by
    rw [show (∑ T ∈ Q, ∑ Z ∈ R, C T Z) = b 1 * c 1 * C B F from hpair B F j k]
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hP]
    ring
  simp only [Finset.sum_add_distrib] at hsum
  rw [hEA, hEB, hEF, hCAB, hCAF, hCBF] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hP, hQ, hR] at hsum
  change a 0 * b 0 * c 0 * t ≤ a 2 * b 0 * c 0 * E A + a 0 * b 2 * c 0 * E B +
      a 0 * b 0 * c 2 * E F +
      a 1 * b 1 * c 0 * _ + a 1 * b 0 * c 1 * _ + a 0 * b 1 * c 1 * _
  rw [hcross A B hAB, hcross A F hAF, hcross B F hBF]
  simpa only [mul_assoc] using hsum
