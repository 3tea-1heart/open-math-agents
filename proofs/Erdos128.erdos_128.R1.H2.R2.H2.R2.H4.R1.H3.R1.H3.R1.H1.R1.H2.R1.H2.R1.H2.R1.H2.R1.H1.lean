import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Bound the total overlap with an anchor neighborhood by counting its incident edges. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ c u i m
  dsimp only
  intro anchor pair overlap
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
  change (n-s i)*q i+s i*(2*e) ≤ l*((n-s i)*s i)+m*q i
  change ∀ j,s j*q i+s i*q j ≤ l*(s i*s j-p i j)+m*p i j+∑ x,b x i*b x j at overlap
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
  have hsi : s i ≤ l := by
    have h := pair u u (by simp)
    rw [Set.union_self, ← anchor] at h
    change 2*s i < n at h
    omega
  have binter (x : V) : (N x ∩ c.colorClass i).ncard = b x i := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext y
    rw [Set.mem_toFinset]
    simp [N, SimpleGraph.neighborSet, F, SimpleGraph.Coloring.colorClass, and_comm]
  have prodBound (x : V) : b x i*(∑ j ∈ J,b x j) ≤ (l-s i)*b x i := by
    by_cases hx : c x = i
    · simp [bzero x hx]
    · have hnot : ¬G.Adj x u := by
        intro h
        apply hx
        have hy : x ∈ G.neighborSet u := h.symm
        rw [← anchor] at hy
        exact hy
      have hu := pair x u hnot
      have hi := Set.ncard_union_add_ncard_inter (N x) (N u)
      change 2*(N x ∪ N u).ncard < n at hu
      have hInter := binter x
      rw [anchor] at hInter
      have hSize : (N u).ncard = s i := congrArg Set.ncard anchor.symm
      rw [hInter, hSize] at hi
      change (N x∪N u).ncard+b x i=d x+s i at hi
      have ht : (∑ j ∈ J,b x j)+b x i=d x :=
        (sum_erase_add _ _ (mem_univ i)).trans (totalValence x)
      rw [mul_comm (l-s i)]
      exact Nat.mul_le_mul_left _ (by omega)
  have crossBound : (∑ j ∈ J, ∑ x,b x i*b x j) ≤ (l-s i)*q i := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    calc
      (∑ x,b x i*(∑ j ∈ J,b x j)) ≤ ∑ x,(l-s i)*b x i :=
        sum_le_sum fun x _ => prodBound x
      _ = (l-s i)*q i := by rw [← mul_sum, totalIncidence]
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
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, hsJ, hpJ] at hsum
  have hc := hsum.trans (Nat.add_le_add_left crossBound _)
  have heqL : (n-s i)*q i+s i*(∑ j,q j) =
      ((n-s i)*q i+s i*(∑ j ∈ J,q j))+s i*q i := by rw [← hqJ, mul_add, add_assoc]
  rw [← totalDegrees, heqL]
  have hle := Nat.add_le_add_right hc (s i*q i)
  refine hle.trans_eq ?_
  have hh : l-s i+s i=l := Nat.sub_add_cancel hsi
  calc
    _ = l*(∑ j ∈ J,(s i*s j-p i j))+m*q i+((l-s i)+s i)*q i := by ring
    _ = l*((∑ j ∈ J,(s i*s j-p i j))+q i)+m*q i := by rw [hh]; ring
    _ = _ := by rw [hmissing]
