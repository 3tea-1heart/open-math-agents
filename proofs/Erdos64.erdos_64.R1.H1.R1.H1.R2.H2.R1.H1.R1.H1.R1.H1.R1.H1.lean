import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Remove a four-cycle through the marked vertex. The remaining graph
has no triangles or squares. The disjoint branch count from my
#390219, now with variable degrees, bounds its sum of squared degrees.
The four-cycle has at most four edges leaving it, so the remaining
degree sum is too large for this bound.
-/

open SimpleGraph Finset

variable {V : Type} (G : SimpleGraph V)

private theorem squareThrough (r : V)
    (hit : ∀ c : (cycleGraph 4).Copy G, r ∈ Set.range c)
    {o x t y : V} (ox : G.Adj o x) (xt : G.Adj x t)
    (ty : G.Adj t y) (yo : G.Adj y o) (ot : o ≠ t) (xy : x ≠ y) :
    r = o ∨ r = x ∨ r = t ∨ r = y := by
  let f : Fin 4 → V := ![o,x,t,y]
  have adj : ∀ ⦃i j : Fin 4⦄, (cycleGraph 4).Adj i j → G.Adj (f i) (f j) := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first | exact ox | exact xt | exact ty | exact yo | exact ox.symm |
        exact xt.symm | exact ty.symm | exact yo.symm | exact absurd h (by decide)
  have inj : Function.Injective f := by
    have := ox.ne
    have := xt.ne
    have := ty.ne
    have := yo.ne
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [f] at h ⊢ <;> grind
  obtain ⟨i,hi⟩ := hit ⟨⟨f,fun h => adj h⟩,inj⟩
  change f i = r at hi
  rw [← hi]
  fin_cases i <;> simp [f]

variable [DecidableRel G.Adj]

private theorem branchSum (r : V)
    (hit : ∀ c : (cycleGraph 4).Copy G, r ∈ Set.range c)
    (noTri : ¬ cycleGraph 3 ⊑ G) (A : Finset V) (out : r ∉ A)
    (o : V) (ho : o ∈ A) :
    (∑ x ∈ A.filter (G.Adj o), (A.filter (G.Adj x)).card) + 1 ≤ A.card := by
  classical
  have independent {x y : V} (ox : G.Adj o x) (oy : G.Adj o y) (xy : G.Adj x y) :
      False := by
    apply noTri
    apply (cycleGraph_isContained_iff (by decide : 2 < 3)).mpr
    refine ⟨o,.cons ox (.cons xy (.cons oy.symm .nil)),?_,rfl⟩
    have := ox.ne
    have := oy.ne
    have := xy.ne
    rw [Walk.cons_isCycle_iff, Walk.isPath_def]
    simp
    grind
  let N (x : V) := A.filter (G.Adj x)
  let L (x : V) := insert x ((N x).erase o)
  have dis : (N o : Set V).PairwiseDisjoint L := by
    intro x hx y hy hxy
    obtain ⟨hx',ox⟩ := mem_filter.mp (show x ∈ N o from hx)
    obtain ⟨hy',oy⟩ := mem_filter.mp (show y ∈ N o from hy)
    apply Finset.disjoint_left.mpr
    intro t ht hu
    simp only [L, N, mem_insert, mem_erase, mem_filter] at ht hu
    rcases ht with rfl | ht
    · exact hu.elim hxy fun h => independent oy ox h.2.2
    rcases hu with rfl | hu
    · exact independent ox oy ht.2.2
    rcases squareThrough G r hit ox ht.2.2 hu.2.2.symm oy.symm (Ne.symm ht.1) hxy with
      h | h | h | h
    · exact out (h.symm ▸ ho)
    · exact out (h.symm ▸ hx')
    · exact out (h.symm ▸ ht.2.1)
    · exact out (h.symm ▸ hy')
  have count : ((N o).biUnion L).card = ∑ x ∈ N o, (N x).card := by
    rw [card_biUnion dis]
    refine sum_congr rfl fun x hx => ?_
    have ox := (mem_filter.mp hx).2
    have h : o ∈ N x := mem_filter.mpr ⟨ho,ox.symm⟩
    unfold L
    rw [card_insert_of_notMem (by simp [N]), card_erase_of_mem h,
      Nat.sub_add_cancel (card_pos.mpr ⟨o,h⟩)]
  have outside : o ∉ (N o).biUnion L := by
    intro h
    obtain ⟨x,hx,ho'⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hx).2.ne (by simpa [L] using ho')
  have sub : insert o ((N o).biUnion L) ⊆ A := by
    apply insert_subset ho
    intro t ht
    obtain ⟨x,hx,ht⟩ := mem_biUnion.mp ht
    rcases mem_insert.mp ht with rfl | ht
    · exact (mem_filter.mp hx).1
    · exact (mem_filter.mp (mem_of_mem_erase ht)).1
  have upper := card_le_card sub
  rw [card_insert_of_notMem outside, count] at upper
  exact upper

private theorem switchSum (A B : Finset V) (f : V → ℕ) :
    (∑ v ∈ A, ∑ x ∈ B.filter (G.Adj v), f x) =
      ∑ x ∈ B, (A.filter (G.Adj x)).card * f x := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [show ∀ v, G.Adj v x ↔ G.Adj x v from fun v => G.adj_comm v x]
  rw [← sum_filter]
  simp

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro V G _ _ r small _ reg _ _ sq allHit noTri large
  classical
  have hit : ∀ c : (cycleGraph 4).Copy G, r ∈ Set.range c := allHit 2 le_rfl
  obtain ⟨c⟩ := sq
  let W := univ.image c
  let A : Finset V := univ \ W
  have wc : W.card = 4 := by
    unfold W
    rw [card_image_of_injective _ (show Function.Injective c from c.injective)]
    simp
  have ac : A.card = Fintype.card V - 4 := by
    rw [show A = univ \ W from rfl, card_sdiff_of_subset (subset_univ W), wc, card_univ]
  have rout : r ∉ A := by
    obtain ⟨i,hi⟩ := hit c
    exact fun h => (mem_sdiff.mp h).2 (mem_image.mpr ⟨i,mem_univ _,hi⟩)
  let d (x : V) := (A.filter (G.Adj x)).card
  let b (x : V) := (W.filter (G.Adj x)).card
  have split (x : V) : d x + b x = 3 := by
    have dis : Disjoint (A.filter (G.Adj x)) (W.filter (G.Adj x)) :=
      Finset.disjoint_left.mpr fun _ hu hv =>
        (mem_sdiff.mp (mem_filter.mp hu).1).2 (mem_filter.mp hv).1
    have union : A ∪ W = univ := by ext v; simp [A]
    unfold d b
    rw [← card_union_of_disjoint dis, ← filter_union, union, ← G.neighborFinset_eq_filter,
      G.card_neighborFinset_eq_degree, reg]
  -- Each vertex of the four-cycle has at most one neighbour in A.
  have boundary (x : V) (hx : x ∈ W) : d x ≤ 1 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have neigh (j : Fin 4) (h : (cycleGraph 4).Adj i j) :
        c j ∈ W.filter (G.Adj (c i)) :=
      mem_filter.mpr ⟨mem_image.mpr ⟨j,mem_univ _,rfl⟩, c.toHom.map_adj h⟩
    have sub : {c (i+1),c (i-1)} ⊆ W.filter (G.Adj (c i)) := by
      refine insert_subset (neigh _ ?_) (singleton_subset_iff.mpr (neigh _ ?_))
      all_goals fin_cases i <;> decide
    have two : 2 ≤ b (c i) := by
      have ne : c (i+1) ≠ c (i-1) := c.injective.ne (by fin_cases i <;> decide)
      simpa [ne, b] using card_le_card sub
    have := split (c i)
    omega
  have cut : ∑ x ∈ A, b x ≤ 4 := by
    have eq := switchSum G A W (fun _ => 1)
    simp at eq
    calc
      _ = ∑ x ∈ W, d x := eq
      _ ≤ ∑ _ ∈ W, 1 := sum_le_sum boundary
      _ = 4 := by simp [wc]
  have total : (∑ x ∈ A, d x) + (∑ x ∈ A, b x) = A.card * 3 := by
    rw [← sum_add_distrib]
    simp [split]
  -- Count ordered pairs at distance one or two in A.
  have upper := sum_le_sum (s := A) (branchSum G r hit noTri A rout)
  rw [sum_add_distrib, switchSum G A A (fun x => (A.filter (G.Adj x)).card)] at upper
  have bound : (∑ x ∈ A, d x * d x) + A.card ≤ A.card * A.card := by
    simpa [d] using upper
  have lower : 5 * (∑ x ∈ A, d x) ≤ (∑ x ∈ A, d x * d x) + A.card * 6 := by
    rw [mul_sum, show A.card * 6 = ∑ _ ∈ A, 6 by simp, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have hd : d x ≤ 3 := by have := split x; omega
    interval_cases d x <;> decide
  exfalso
  have key : 9 * A.card ≤ A.card * A.card + 20 := by omega
  have low : 4 ≤ A.card := by omega
  have high : A.card ≤ 6 := by omega
  interval_cases A.card <;> omega
