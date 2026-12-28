import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count pairs and edge degree sums by color, then bound the squared incidences. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ c K m
  dsimp only
  intro degreeCap edgeBound hNonedge i
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let l := (n-1)/2
  let N := G.neighborSet
  let d (x : V) := (N x).ncard
  let s (j : Fin 4) := (c.colorClass j).ncard
  let F (j : Fin 4) := univ.filter fun x : V => c x = j
  let a (x y : V) : ℕ := if G.Adj x y then 1 else 0
  let p (j k : Fin 4) := ∑ x ∈ F j, ∑ y ∈ F k, a x y
  let q (j : Fin 4) := ∑ k, p j k
  let b (x : V) (j : Fin 4) := #((F j).filter (G.Adj x))
  let J := (univ : Finset (Fin 4)).erase i
  let C (j k : Fin 4) := min m (K j + K k)
  let W := ∑ j,C i j*p i j
  have hF (j : Fin 4) : #(F j) = s j := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [F, SimpleGraph.Coloring.colorClass]
  have splitColors (f : V → ℕ) : (∑ x, f x) = ∑ k, ∑ x ∈ F k, f x :=
    (sum_fiberwise_of_maps_to (g := c) (s := univ) (t := univ) (by simp) f).symm
  have hb (x : V) (j : Fin 4) : b x j = ∑ y ∈ F j, a x y := card_filter _ _
  have degreeSum (x : V) : (∑ y, a x y) = d x := by
    unfold d N
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, G.card_neighborSet_eq_degree,
      SimpleGraph.degree, G.neighborFinset_eq_filter, card_filter]
  have totalSizes : (∑ j,s j) = n := by
    simpa only [sum_const, Nat.nsmul_eq_mul, mul_one, hF, card_univ, n] using
      (splitColors (fun _ => 1)).symm
  have totalValence (x : V) : (∑ j,b x j) = d x := by
    simp only [hb]
    exact (splitColors (a x)).symm.trans (degreeSum x)
  have row (j : Fin 4) : q j = ∑ y ∈ F j,d y := by
    unfold q p
    rw [sum_comm]
    exact sum_congr rfl fun y _ => (splitColors (a y)).symm.trans (degreeSum y)
  have totalIncidence : (∑ x,b x i) = q i := by
    simp only [hb, row i]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [← degreeSum]
    apply sum_congr rfl
    intro x _
    simp only [a, G.adj_comm x y]
  have totalDegrees : (∑ j,q j) = 2*e := by
    simp only [row]
    rw [← splitColors]
    have hdegree (x : V) : d x = G.degree x := by
      rw [show d x = (G.neighborSet x).ncard from rfl, Set.ncard_eq_toFinset_card',
        Set.toFinset_card, G.card_neighborSet_eq_degree]
    simp_rw [hdegree]
    rw [G.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, G.coe_edgeFinset]
  have bzero (x : V) (hx : c x = i) : b x i = 0 := by
    apply card_eq_zero.mpr
    ext y
    simp only [mem_filter, F, mem_univ, true_and, notMem_empty, iff_false]
    intro h
    exact c.valid h.2 (hx.trans h.1.symm)
  have hdiag : p i i = 0 := by
    unfold p
    apply sum_eq_zero
    intro x hx
    exact (hb x i).symm.trans (bzero x (by simpa [F] using hx))
  have hcap (j : Fin 4) : p i j ≤ s i*s j := by
    calc
      p i j ≤ ∑ _ ∈ F i, ∑ _ ∈ F j, (1 : ℕ) := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        by_cases h : G.Adj x y <;> simp [a, h]
      _ = s i*s j := by simp [hF]
  have localEdge (x y : V) (h : G.Adj x y) : d x+d y ≤ C (c x) (c y) :=
    le_min (edgeBound x y h) (Nat.add_le_add (degreeCap x) (degreeCap y))
  have overlap (j : Fin 4) :
      s j*q i+s i*q j≤l*(s i*s j-p i j)+C i j*p i j+∑ x,b x i*b x j := by
    have common (x y : V) : (N x ∩ N y).ncard = ∑ z, a z x*a z y := by
      have eq : ((N x ∩ N y).toFinset) = univ.filter (fun z => G.Adj x z ∧ G.Adj y z) := by
        ext z
        simp [N, SimpleGraph.neighborSet]
      rw [Set.ncard_eq_toFinset_card', eq, card_filter]
      apply sum_congr rfl
      intro z _
      unfold a
      simp only [G.adj_comm z x, G.adj_comm z y]
      by_cases hx : G.Adj x z <;> by_cases hy : G.Adj y z <;> simp [hx, hy]
    have overlapCount :
        (∑ x ∈ F i, ∑ y ∈ F j, (N x ∩ N y).ncard) = ∑ z, b z i*b z j := by
      simp only [common]
      calc
        (∑ x ∈ F i, ∑ y ∈ F j, ∑ z, a z x*a z y) =
            ∑ x ∈ F i, ∑ z, ∑ y ∈ F j, a z x*a z y :=
          sum_congr rfl (fun x _ => sum_comm)
        _ = ∑ z, ∑ x ∈ F i, ∑ y ∈ F j, a z x*a z y := sum_comm
        _ = ∑ z, b z i*b z j := by
          apply sum_congr rfl
          intro z _
          rw [hb z i, hb z j, sum_mul]
          simp_rw [mul_sum]
    have missing :
        (∑ x ∈ F i, ∑ y ∈ F j, (1-a x y)) = s i*s j-p i j := by
      have total :
          (∑ x ∈ F i, ∑ y ∈ F j, (1-a x y)) + p i j = s i*s j := by
        unfold p
        simp only [← sum_add_distrib]
        calc
          (∑ x ∈ F i, ∑ y ∈ F j, (1-a x y+a x y)) =
              ∑ _ ∈ F i, ∑ _ ∈ F j, (1 : ℕ) := by
            apply sum_congr rfl
            intro x _
            apply sum_congr rfl
            intro y _
            by_cases h : G.Adj x y <;> simp [a, h]
          _ = s i*s j := by simp [hF]
      omega
    have point (x y : V) (hx : x ∈ F i) (hy : y ∈ F j) :
        d x+d y ≤ l*(1-a x y)+C i j*a x y+(N x∩N y).ncard := by
      by_cases h : G.Adj x y
      · have cap := localEdge x y h
        have hxi : c x = i := by simpa [F] using hx
        have hyj : c y = j := by simpa [F] using hy
        rw [hxi, hyj] at cap
        simpa [a, h] using cap.trans (Nat.le_add_right (C i j) (N x∩N y).ncard)
      · have hu := hNonedge x y h
        have hc := Set.ncard_union_add_ncard_inter (N x) (N y)
        simp only [a, if_neg h, Nat.sub_zero, mul_one, mul_zero, add_zero]
        change (N x).ncard+(N y).ncard ≤ (n-1)/2+(N x∩N y).ncard
        change 2*(N x∪N y).ncard < n at hu
        omega
    have pairDegrees :
        (∑ x ∈ F i, ∑ y ∈ F j, (d x+d y)) = s j*q i+s i*q j := by
      simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, hF, ← mul_sum, ← row]
    have bound := sum_le_sum (s := F i) fun x hx =>
      sum_le_sum (s := F j) fun y hy => point x y hx hy
    rw [pairDegrees] at bound
    simpa only [sum_add_distrib, ← mul_sum, missing, overlapCount, p] using bound
  refine ⟨overlap, ?_⟩
  change (n-s i)*((n-s i)*q i+s i*(2*e)+l*q i+(∑ x ∈ F i,d x^2))+q i^2 ≤
    (n-s i)*(l*((n-s i)*s i)+2*W+s i*q i)
  have hsJ : (∑ j ∈ J,s j) = n-s i := by
    have h := (sum_erase_add _ s (mem_univ i)).trans totalSizes
    change (∑ j ∈ J,s j)+s i=n at h
    omega
  have hpJ : (∑ j ∈ J,p i j) = q i := by
    simpa only [J, hdiag, add_zero] using sum_erase_add univ (p i) (mem_univ i)
  have hqJ : (∑ j ∈ J,q j)+q i = ∑ j,q j := sum_erase_add _ _ (mem_univ i)
  have hmissing : (∑ j ∈ J,(s i*s j-p i j))+q i = (n-s i)*s i := by
    rw [← hpJ, ← sum_add_distrib]
    simp_rw [Nat.sub_add_cancel (hcap _)]
    rw [← mul_sum, hsJ, mul_comm]
  have hsum := sum_le_sum (s := J) fun j _ => overlap j
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, hsJ] at hsum
  have weightedRow : (∑ j ∈ J,C i j*p i j) = W := by
    simpa only [J, hdiag, mul_zero, add_zero, W] using
      sum_erase_add univ (fun j => C i j*p i j) (mem_univ i)
  rw [weightedRow] at hsum
  let I := ∑ x,b x i*d x
  let S := ∑ x,b x i^2
  let M := ∑ x ∈ F i,d x^2
  let cross := ∑ j ∈ J,∑ x,b x i*b x j
  let P := ∑ j ∈ J,(s i*s j-p i j)
  have incIdentity : cross+S=I := by
    unfold cross S I
    rw [sum_comm, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have h := (sum_erase_add _ (b x) (mem_univ i)).trans (totalValence x)
    change (∑ j ∈ J,b x j)+b x i=d x at h
    rw [pow_two, ← mul_sum, ← mul_add, h]
  have hsym (x y : V) : a x y = a y x := by simp [a, G.adj_comm x y]
  have edgeIdentity :
      I+M = ∑ y ∈ F i,∑ x,a y x*(d x+d y) := by
    have hI : I = ∑ y ∈ F i,∑ x,a y x*d x := by
      unfold I
      simp only [hb, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      exact sum_congr rfl fun x _ => congrArg (· * d x) (hsym x y)
    have hM : M = ∑ y ∈ F i,∑ x,a y x*d y := by
      unfold M
      simp only [← sum_mul, degreeSum, pow_two]
    rw [hI, hM, ← sum_add_distrib]
    simp_rw [← sum_add_distrib, ← mul_add]
  have incidentBound : I+M ≤ W := by
    rw [edgeIdentity]
    have split (y : V) :
        (∑ x,a y x*(d x+d y)) = ∑ j,∑ x ∈ F j,a y x*(d x+d y) :=
      splitColors _
    simp_rw [split]
    rw [sum_comm]
    unfold W
    apply sum_le_sum
    intro j _
    simp only [p, mul_sum]
    apply sum_le_sum
    intro y hy
    apply sum_le_sum
    intro x hx
    have hxi : c x = j := by simpa [F] using hx
    have hyi : c y = i := by simpa [F] using hy
    by_cases h : G.Adj y x
    · have bound := localEdge y x h
      rw [hxi, hyi] at bound
      simpa only [a, if_pos h, one_mul, mul_one, add_comm (d x)] using bound
    · simp [a, h]
  let L := univ \ F i
  have outside (f : V → ℕ) (hf : ∀ x ∈ F i, f x = 0) :
      ∑ x ∈ L,f x = ∑ x,f x := by
    have h := sum_sdiff (f := f) (subset_univ (F i))
    simpa only [L, sum_eq_zero hf, add_zero] using h
  have hout : #L = n-s i := by
    simp only [L, card_sdiff_of_subset (subset_univ _), card_univ, hF, n]
  have squareBound : (q i)^2 ≤ (n-s i)*S := by
    have hv (x : V) (hx : x ∈ F i) : b x i = 0 := bzero x (by simpa [F] using hx)
    have hsq (x : V) (hx : x ∈ F i) : b x i^2 = 0 := by simp [hv x hx]
    have h := sq_sum_le_card_mul_sum_sq (s := L) (f := fun x => b x i)
    rw [outside _ hv, totalIncidence, hout, outside _ hsq] at h
    exact h
  have rowBound : (n-s i)*q i+s i*(2*e)+l*q i+M+S ≤
      l*((n-s i)*s i)+2*W+s i*q i := by
    change (n-s i)*q i+s i*(∑ j ∈ J,q j) ≤ l*P+W+cross at hsum
    have ht : (n-s i)*q i+s i*(2*e) =
        ((n-s i)*q i+s i*(∑ j ∈ J,q j))+s i*q i := by
      rw [← totalDegrees, ← hqJ, mul_add, add_assoc]
    have hp : l*P+l*q i=l*((n-s i)*s i) := by
      rw [← mul_add, show P+q i=(n-s i)*s i from hmissing]
    rw [ht, ← hp]
    omega
  exact (Nat.add_le_add_left squareBound _).trans (by
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ rowBound)
