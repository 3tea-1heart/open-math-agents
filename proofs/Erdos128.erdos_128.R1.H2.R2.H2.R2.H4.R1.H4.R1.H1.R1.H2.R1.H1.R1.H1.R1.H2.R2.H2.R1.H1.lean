import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1

/-! A sparse half when the residual has nine vertices. -/

open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (two_mul_induce_edgeSet_ncard)

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.H1 := by
  classical
  intro V _ G _ u v
  dsimp only
  intro htf hn hr hpair hdeg huv hord hheavy hsum f c finj fixes sides step missing
  have crossEdges_eq_sum_ite {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (A B : Finset V) :
      (∑ x ∈ A, #(B.filter (G.Adj x))) = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
    simp only [Finset.card_filter]
  have crossEdges_comm {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (A B : Finset V) : (∑ x ∈ A, #(B.filter (G.Adj x))) = (∑ x ∈ B, #(A.filter (G.Adj x))) := by
    rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    simp [G.adj_comm]
  have crossEdges_self_eq_two_mul_induce {V : Type} [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
      (∑ x ∈ S, #(S.filter (G.Adj x))) = 2 * (G.induce (S : Set V)).edgeSet.ncard :=
    (two_mul_induce_edgeSet_ncard G S).symm
  have crossEdges_union_left {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {A B C : Finset V} (hAB : Disjoint A B) :
      (∑ x ∈ (A ∪ B), #(C.filter (G.Adj x))) = (∑ x ∈ A, #(C.filter (G.Adj x))) + (∑ x ∈ B, #(C.filter (G.Adj x))) := by
    exact Finset.sum_union hAB
  have crossEdges_union_right {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {A B C : Finset V} (hBC : Disjoint B C) :
      (∑ x ∈ A, #((B ∪ C).filter (G.Adj x))) = (∑ x ∈ A, #(B.filter (G.Adj x))) + (∑ x ∈ A, #(C.filter (G.Adj x))) := by
    rw [crossEdges_comm, crossEdges_union_left G hBC, crossEdges_comm, crossEdges_comm G C A]
  have crossEdges_indep_self {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {S : Finset V} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
      (∑ x ∈ S, #(S.filter (G.Adj x))) = 0 := by
    rw [crossEdges_eq_sum_ite]
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    simp [hS x hx y hy]
  have crossEdges_bipartite_eq_induce {V : Type} [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      {A B : Finset V} (hAB : Disjoint A B)
      (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
      (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
      (∑ x ∈ A, #(B.filter (G.Adj x))) = (G.induce ((A ∪ B : Finset V) : Set V)).edgeSet.ncard := by
    have h1 := crossEdges_self_eq_two_mul_induce G (A ∪ B)
    rw [crossEdges_union_left G hAB, crossEdges_union_right G hAB, crossEdges_union_right G hAB,
        crossEdges_indep_self G hA, crossEdges_indep_self G hB, crossEdges_comm G B A] at h1
    omega
  let n := Fintype.card V
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  let A := G.neighborSet u
  let B := G.neighborSet v
  let F := B.toFinset
  have hAB : Disjoint A B := Set.disjoint_left.2 fun z hzu hzv =>
    (G.isIndepSet_neighborSet_of_triangleFree htf z) hzu.symm hzv.symm huv.ne huv
  have hR (z : R) : z.1 ∉ A ∧ z.1 ∉ B :=
    ⟨fun h => z.2.2 (Or.inl h), fun h => z.2.2 (Or.inr h)⟩
  have sumcard : A.ncard + B.ncard + R.ncard = n := by
    simpa [R, A, B, ← Set.compl_eq_univ_sdiff, Set.ncard_union_eq hAB, Nat.card_eq_fintype_card]
      using Set.ncard_add_ncard_compl (A ∪ B)
  change A.ncard ≤ B.ncard at hord
  change n < 2 * (A.ncard + B.ncard) at hheavy
  have hBdeg : 200 * B.ncard < 69 * n := hdeg v
  have hF : F.card = B.ncard := (Set.ncard_eq_toFinset_card' B).symm
  obtain ⟨x, y, hxy, hmiss⟩ := missing
  -- Use the classes at offsets 0, 2, and 4 from the missing edge.
  let i := c x
  let p := f i
  let q := f (i + 2)
  let s := f (i + 4)
  have cx : c x = i := rfl
  have cy : c y = i + 1 := hxy.symm
  have cp : c p = i := fixes _
  have cq : c q = i + 2 := fixes _
  have cs : c s = i + 4 := fixes _
  have offsets : ∀ j : Fin 7, j ≠ j+2 ∧ j ≠ j+4 ∧ j+2 ≠ j+4 ∧
      j-1 ≠ j+1 := by decide
  have nonconsecutive : ∀ j k l : Fin 7,
      (k=j ∨ k=j+2 ∨ k=j+4) → (l=j ∨ l=j+2 ∨ l=j+4) → k+1≠l := by decide
  have x_ne : x ≠ p := by
    intro eq
    apply hmiss
    rw [eq]
    exact (sides y i).2 (Or.inl (by rw [cy]; exact (add_sub_cancel_right i (1 : Fin 7)).symm))
  have y_ne : y ≠ f (i+1) := by
    intro eq
    apply hmiss
    rw [eq]
    exact ((sides x (i+1)).2 (Or.inr rfl)).symm
  have ncard_ge (z : R) : 2 ≤ (G.neighborSet z.1 ∩ R).ncard := by
    let k := c z
    have hd : (f (k-1)).1 ≠ (f (k+1)).1 := fun eq =>
      (offsets k).2.2.2 (finj (Subtype.ext eq))
    have hsub : ({(f (k-1)).1, (f (k+1)).1} : Set V) ⊆ G.neighborSet z.1 ∩ R := by
      intro a ha
      rcases Set.mem_insert_iff.1 ha with e | e
      · subst a
        exact ⟨((sides z (k-1)).2 (Or.inl rfl)).symm, (f (k-1)).2⟩
      · have eq := Set.mem_singleton_iff.1 e
        subst a
        exact ⟨((sides z (k+1)).2 (Or.inr rfl)).symm, (f (k+1)).2⟩
    simpa [Set.ncard_pair hd] using Set.ncard_le_ncard hsub
  have ncard_with_y (z : R) (hyz : G.Adj z.1 y.1) :
      3 ≤ (G.neighborSet z.1 ∩ R).ncard := by
    let k := c z
    have hy_ne (l : Fin 7) : y.1 ≠ (f l).1 := by
      intro eq
      have eq' := Subtype.ext eq
      apply y_ne
      have hl : l = i+1 := (fixes l).symm.trans ((congrArg c eq').symm.trans cy)
      simpa [hl] using eq'
    have hd : (f (k-1)).1 ≠ (f (k+1)).1 := fun eq =>
      (offsets k).2.2.2 (finj (Subtype.ext eq))
    have hsub : ({y.1, (f (k-1)).1, (f (k+1)).1} : Set V) ⊆
        G.neighborSet z.1 ∩ R := by
      intro a ha
      rcases Set.mem_insert_iff.1 ha with e | e
      · subst a
        exact ⟨hyz, y.2⟩
      · rcases Set.mem_insert_iff.1 e with e | e
        · subst a
          exact ⟨((sides z (k-1)).2 (Or.inl rfl)).symm, (f (k-1)).2⟩
        · have eq := Set.mem_singleton_iff.1 e
          subst a
          exact ⟨((sides z (k+1)).2 (Or.inr rfl)).symm, (f (k+1)).2⟩
    have hm : y.1 ∉ ({(f (k-1)).1, (f (k+1)).1} : Set V) := by
      simp [hy_ne]
    calc
      3 = ({y.1, (f (k-1)).1, (f (k+1)).1} : Set V).ncard := by
        rw [Set.ncard_insert_of_notMem hm, Set.ncard_pair hd]
      _ ≤ _ := Set.ncard_le_ncard hsub
  -- The vertex y is an additional residual neighbor of p and q.
  have hpy : G.Adj p.1 y.1 :=
    (sides y i).2 (Or.inl (by rw [cy]; exact (add_sub_cancel_right i (1 : Fin 7)).symm))
  have hqy : G.Adj q.1 y.1 :=
    (sides y (i+2)).2 (Or.inr (by rw [cy]; exact (add_assoc i 1 1).symm))
  have hpdeg := ncard_with_y p hpy
  have hqdeg := ncard_with_y q hqy
  have hsdeg := ncard_ge s
  have hxdeg := ncard_ge x
  -- The neighborhood union includes A, the neighbors in B, and the residual neighbors.
  have bound (z : R) : 2 * (A.ncard + (F.filter (G.Adj z.1)).card +
      (G.neighborSet z.1 ∩ R).ncard) < n := by
    let D := G.neighborSet z.1 ∩ B
    let L := G.neighborSet z.1 ∩ R
    have hD : (↑(F.filter (G.Adj z.1)) : Set V) = D := by
      ext a
      simp [F, D, SimpleGraph.mem_neighborSet, and_comm]
    have hd : D.ncard = (F.filter (G.Adj z.1)).card := by
      rw [← hD, Set.ncard_coe_finset]
    have aDisj : Disjoint A D := Set.disjoint_left.2 fun a ha hd =>
      Set.disjoint_left.1 hAB ha hd.2
    have rDisj : Disjoint (A ∪ D) L := Set.disjoint_left.2 fun a ha hl =>
      ha.elim (hR ⟨a, hl.2⟩).1 (fun hh => (hR ⟨a, hl.2⟩).2 hh.2)
    have sub : (A ∪ D) ∪ L ⊆ A ∪ G.neighborSet z.1 := by
      intro a ha
      exact ha.elim (fun hh => hh.elim Or.inl (fun h => Or.inr h.1)) (fun h => Or.inr h.1)
    have hcard := Set.ncard_le_ncard sub
    rw [Set.ncard_union_eq rDisj, Set.ncard_union_eq aDisj, hd] at hcard
    have hnuz : ¬G.Adj u z.1 := (hR z).1
    have hp := hpair u z.1 hnuz
    change 2 * (A ∪ G.neighborSet z.1).ncard < n at hp
    change 2 * (A.ncard + (F.filter (G.Adj z.1)).card + L.ncard) < n
    omega
  have bp := bound p
  have bq := bound q
  have bs := bound s
  have bx := bound x
  have xp : x.1 ≠ p.1 := fun e => x_ne (Subtype.ext e)
  have xq : x.1 ≠ q.1 := fun e => (offsets i).1 (cx.symm.trans ((congrArg c (Subtype.ext e)).trans cq))
  have xs : x.1 ≠ s.1 := fun e => (offsets i).2.1 (cx.symm.trans ((congrArg c (Subtype.ext e)).trans cs))
  have pq : p.1 ≠ q.1 := fun e => (offsets i).1 (cp.symm.trans ((congrArg c (Subtype.ext e)).trans cq))
  have ps : p.1 ≠ s.1 := fun e => (offsets i).2.1 (cp.symm.trans ((congrArg c (Subtype.ext e)).trans cs))
  have qs : q.1 ≠ s.1 := fun e => (offsets i).2.2.1 (cq.symm.trans ((congrArg c (Subtype.ext e)).trans cs))
  let X₃ : Finset V := {p.1, q.1, s.1}
  let X₄ : Finset V := insert x.1 X₃
  have xnot : x.1 ∉ X₃ := by simp [X₃, xp, xq, xs]
  have qnot : q.1 ∉ ({s.1} : Finset V) := by simp [qs]
  have pnot : p.1 ∉ ({q.1, s.1} : Finset V) := by simp [pq, ps]
  have card3 : X₃.card = 3 := by
    simp [X₃, Finset.card_insert_of_notMem, pnot, qnot]
  have card4 : X₄.card = 4 := by
    change (insert x.1 X₃).card = 4
    rw [Finset.card_insert_of_notMem xnot, card3]
  have sum3 : (∑ z ∈ X₃, (F.filter (G.Adj z)).card) =
      (F.filter (G.Adj p.1)).card + (F.filter (G.Adj q.1)).card +
      (F.filter (G.Adj s.1)).card := by
    simp [X₃, Finset.sum_insert, pnot, qnot, Nat.add_assoc]
  have sum4 : (∑ z ∈ X₄, (F.filter (G.Adj z)).card) =
      (F.filter (G.Adj x.1)).card + ∑ z ∈ X₃, (F.filter (G.Adj z)).card := Finset.sum_insert xnot
  have X₃sub : X₃ ⊆ X₄ := Finset.subset_insert _ _
  have X₄classes : ∀ z ∈ X₄, ∃ a : R, a.1 = z ∧ (c a = i ∨ c a = i+2 ∨ c a = i+4) := by
    intro z hz
    simp only [X₄, X₃, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with e | e | e | e
    · exact ⟨x, e.symm, Or.inl cx⟩
    · exact ⟨p, e.symm, Or.inl cp⟩
    · exact ⟨q, e.symm, Or.inr (Or.inl cq)⟩
    · exact ⟨s, e.symm, Or.inr (Or.inr cs)⟩
  have certify (X : Finset V) (hX : X ⊆ X₄) (half : n/2 ≤ B.ncard + X.card)
      (sparse : 50 * (∑ z ∈ X, (F.filter (G.Adj z)).card) ≤ n^2) :
      ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*(G.induce S).edgeSet.ncard ≤ n^2 := by
    have indep : ∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b := by
      intro a ha b hb he
      obtain ⟨z, rfl, hz⟩ := X₄classes a (hX ha)
      obtain ⟨w, rfl, hw⟩ := X₄classes b (hX hb)
      exact (step z w he).elim (nonconsecutive i _ _ hz hw) (nonconsecutive i _ _ hw hz)
    have indepF : ∀ a ∈ F, ∀ b ∈ F, ¬ G.Adj a b := by
      intro a ha b hb he
      exact (G.isIndepSet_neighborSet_of_triangleFree htf v)
        (Set.mem_toFinset.1 ha) (Set.mem_toFinset.1 hb) he.ne he
    have disj : Disjoint X F := by
      refine Finset.disjoint_left.2 fun a ha hb => ?_
      obtain ⟨z, rfl, _⟩ := X₄classes a (hX ha)
      exact (hR z).2 (Set.mem_toFinset.1 hb)
    refine ⟨↑(X ∪ F), ?_, ?_⟩
    · rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint disj, hF]
      omega
    · rwa [← crossEdges_bipartite_eq_induce G disj indep indepF]
  change 19 ≤ n at hn
  change R.ncard = 9 at hr
  change 8 * (A.ncard + B.ncard) < 5 * n at hsum
  have hnmax : n ≤ 23 := by omega
  have three (useThree : n = 19 ∧ B.ncard = 6 ∨ n = 21 ∧ B.ncard = 7) :
      ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*(G.induce S).edgeSet.ncard ≤ n^2 := by
    refine certify X₃ X₃sub ?_ ?_
    · omega
    · rw [sum3]
      rcases useThree with ⟨e, h⟩ | ⟨e, h⟩ <;>
        rw [e] at bp bq bs ⊢ <;> norm_num <;> omega
  by_cases h : n = 19 ∧ B.ncard = 6 ∨ n = 21 ∧ B.ncard = 7
  · exact three h
  · refine certify X₄ Subset.rfl ?_ ?_
    · omega
    · rw [sum4, sum3]
      interval_cases n <;> norm_num <;> omega
