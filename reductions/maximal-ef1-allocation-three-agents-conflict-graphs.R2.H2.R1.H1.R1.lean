import OMAReductions.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2_H2_R1

-- Reduction maximal-ef1-allocation-three-agents-conflict-graphs.R2.H2.R1.H1.R1
-- Credit: @minimumnz
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/maximal-ef1-allocation-three-agents-conflict-graphs.R2.lean
-- Uses the forced_position and weak_comparison lemmas by @Qwert-ly.
/-!
A path criterion for three agents with possibly distinct values.
A bundle position is acceptable to an agent when giving it to that agent
passes all her EF1 comparisons. Call a triple covered if each position is
acceptable to at least one agent. An allocation balanced under one agent's
valuation is covered.

At a covered maximal feasible triple without a successful permutation,
Hall deficiency forces two agents to accept only the same position.
Their common position cannot change in one move removing and adding at
most one good in each bundle. Indeed two successive pairs share an agent,
whose strict comparisons would then contradict one another.

Consequently a path of covered maximal feasible triples to a cyclic rotation
gives a solution. The remaining cases distinguish a disconnection even
without coverage from a barrier caused by a unanimously rejected bundle.
The move condition is inspired by the two-agent adjacency in Section 3
of Dividing Conflicting Items Fairly, arXiv:2506.14149.
-/

namespace OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2_H2_R1_H1_R1
open Finset
open OMA.S_maximal_ef1_allocation_three_agents_conflict_graphs
open OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2
  (forced_position weak_comparison)

variable {m : ℕ}

private lemma forced_pair (G : SimpleGraph (Fin m)) (v : Fin 3 → Fin m → ℝ)
    (hv : ∀ i g, 0 ≤ v i g)
    (hn : ¬ ∃ B, IsFeasible G B ∧ IsMaximal G B ∧ IsEF1 v B)
    (A : Fin 3 → Finset (Fin m)) (hf : IsFeasible G A) (hm : IsMaximal G A)
    (hc : ∀ r, ∃ i, ∀ j, A j = ∅ ∨ ∃ g ∈ A j,
      (∑ y ∈ (A j).erase g, v i y) ≤ ∑ y ∈ A r, v i y) :
    ∃ r, ∃ T : Finset (Fin 3), 2 ≤ T.card ∧ ∀ i ∈ T, ∀ s, s ≠ r →
      A r ≠ ∅ ∧ ∀ g ∈ A r, (∑ y ∈ A s, v i y) < ∑ y ∈ (A r).erase g, v i y := by
  classical
  let ok := fun i r => ∀ j, A j = ∅ ∨ ∃ g ∈ A j,
      (∑ y ∈ (A j).erase g, v i y) ≤ ∑ y ∈ A r, v i y
  let N := fun i => univ.filter (ok i)
  have hex (i : Fin 3) : (N i).Nonempty := by
    obtain ⟨r, _, hr⟩ := exists_max_image univ (fun j => ∑ y ∈ A j, v i y) univ_nonempty
    exact ⟨r, mem_filter.mpr ⟨mem_univ _, fun j =>
      weak_comparison (hv i) (A r) (A j) (hr j (mem_univ _))⟩⟩
  have bad : ¬ ∀ T : Finset (Fin 3), T.card ≤ (T.biUnion N).card := by
    intro h
    obtain ⟨p, hp, hN⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp h
    apply hn
    refine ⟨fun i => A (p i), ⟨fun i j hij => hf.1 _ _ (hp.ne hij), fun i => hf.2 (p i)⟩, ?_, ?_⟩
    · intro x hx i
      refine hm x ?_ (p i)
      intro j
      obtain ⟨k, rfl⟩ := (Finite.surjective_of_injective hp) j
      exact hx k
    · exact fun i j => (mem_filter.mp (hN i)).2 (p j)
  push Not at bad
  obtain ⟨T, hT⟩ := bad
  have htu : T ≠ univ := by
    intro h
    have heq : T.biUnion N = univ := by
      apply eq_univ_of_forall
      intro r
      obtain ⟨i, hi⟩ := hc r
      exact mem_biUnion.mpr ⟨i, h.symm ▸ mem_univ i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    rw [heq, h] at hT
    exact (lt_irrefl _ hT)
  have h3 : T.card < 3 := by
    simpa using card_lt_card (show T ⊂ univ from ssubset_univ_iff.mpr htu)
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨r, hr⟩ := hex i
  have hr' : r ∈ T.biUnion N := mem_biUnion.mpr ⟨i, hi, hr⟩
  have hpos := card_pos.mpr (show (T.biUnion N).Nonempty from ⟨r, hr'⟩)
  refine ⟨r, T, by omega, ?_⟩
  intro j hj
  apply forced_position (v j) (hv j) A r
  intro a ha
  exact card_le_one_iff.mp (show (T.biUnion N).card ≤ 1 by omega)
    (mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨mem_univ _, ha⟩⟩) hr'

private lemma shared (s t : Finset (Fin 3)) (hs : 2 ≤ s.card) (ht : 2 ≤ t.card) :
    ∃ i ∈ s, i ∈ t := by
  by_contra! h
  have hd : Disjoint s t := disjoint_left.mpr h
  have hl := card_le_univ (s ∪ t)
  rw [card_union_of_disjoint hd, Fintype.card_fin] at hl
  omega

private lemma survives (v : Fin m → ℝ) (hv : ∀ x, 0 ≤ v x)
    (X Y Z : Finset (Fin m)) (hx : X ≠ ∅)
    (h : ∀ g ∈ X, (∑ y ∈ Y, v y) < ∑ y ∈ X.erase g, v y)
    (hd : (X \ Z).card ≤ 1) : (∑ y ∈ Y, v y) < ∑ y ∈ Z, v y := by
  have hex : ∃ g ∈ X, X.erase g ⊆ Z := by
    by_cases hn : (X \ Z).Nonempty
    · obtain ⟨g, hg⟩ := hn
      refine ⟨g, (mem_sdiff.mp hg).1, ?_⟩
      intro y hy
      by_contra hnot
      exact (mem_erase.mp hy).1 (card_le_one_iff.mp hd
        (mem_sdiff.mpr ⟨(mem_erase.mp hy).2, hnot⟩) hg)
    · obtain ⟨g, hg⟩ := nonempty_iff_ne_empty.mpr hx
      refine ⟨g, hg, ?_⟩
      intro y hy
      by_contra hnot
      exact hn ⟨y, mem_sdiff.mpr ⟨(mem_erase.mp hy).2, hnot⟩⟩
  obtain ⟨g, hg, hs⟩ := hex
  exact (h g hg).trans_le (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => hv x))

private lemma path_barrier (G : SimpleGraph (Fin m)) (v : Fin 3 → Fin m → ℝ)
    (hv : ∀ i g, 0 ≤ v i g)
    (hn : ¬ ∃ B, IsFeasible G B ∧ IsMaximal G B ∧ IsEF1 v B) :
    let valid := fun A => IsFeasible G A ∧ IsMaximal G A
    let covered := fun A : Fin 3 → Finset (Fin m) => ∀ r, ∃ i, ∀ j, A j = ∅ ∨
      ∃ g ∈ A j, (∑ y ∈ (A j).erase g, v i y) ≤ ∑ y ∈ A r, v i y
    let step := fun A B : Fin 3 → Finset (Fin m) => ∀ i,
      (A i \ B i).card ≤ 1 ∧ (B i \ A i).card ≤ 1
    ∀ A, valid A → covered A →
      ¬ Relation.ReflTransGen (fun X Y => step X Y ∧ valid Y ∧ covered Y)
        A (fun i => A (i + 1)) := by
  intro valid covered step A ha hc
  let mark := fun (X : Fin 3 → Finset (Fin m)) (r : Fin 3) =>
    ∃ T : Finset (Fin 3), 2 ≤ T.card ∧ ∀ i ∈ T, ∀ s, s ≠ r →
      X r ≠ ∅ ∧ ∀ g ∈ X r, (∑ y ∈ X s, v i y) < ∑ y ∈ (X r).erase g, v i y
  have stable (X Y) (r s) (hX : mark X r) (hY : mark Y s) (hmove : step X Y) : r = s := by
    by_contra hrs
    obtain ⟨T, hT, h⟩ := hX
    obtain ⟨U, hU, h'⟩ := hY
    obtain ⟨i, hi, hi'⟩ := shared T U hT hU
    obtain ⟨hne, hlt⟩ := h i hi s (Ne.symm hrs)
    obtain ⟨hne', hlt'⟩ := h' i hi' r hrs
    exact (survives (v i) (hv i) (X r) (X s) (Y r) hne hlt (hmove r).1).asymm
      (survives (v i) (hv i) (Y s) (Y r) (X s) hne' hlt' (hmove s).2)
  obtain ⟨r, hr⟩ : ∃ r, mark A r := forced_pair G v hv hn A ha.1 ha.2 hc
  have along (B) (h : Relation.ReflTransGen (fun X Y => step X Y ∧ valid Y ∧ covered Y) A B) :
      mark B r := by
    induction h with
    | refl => exact hr
    | @tail X Y _ last ih =>
      obtain ⟨s, hs⟩ : ∃ s, mark Y s :=
        forced_pair G v hv hn Y last.2.1.1 last.2.1.2 last.2.2
      rw [stable X Y r s ih hs last.1]
      exact hs
  intro path
  obtain ⟨T, hT, ht⟩ := hr
  obtain ⟨U, hU, hu⟩ := along _ path
  obtain ⟨i, hi, hj⟩ := shared T U hT hU
  have h1 : r + 1 ≠ r := (by decide : ∀ u : Fin 3, u + 1 ≠ u) r
  have h2 : r + 2 ≠ r := (by decide : ∀ u : Fin 3, u + 2 ≠ u) r
  have h3 : r + 2 + 1 = r := (by decide : ∀ u : Fin 3, u + 2 + 1 = u) r
  have hlt := ht i hi (r + 1) h1
  have hlt' := hu i hj (r + 2) h2
  dsimp only at hlt'
  rw [h3] at hlt'
  exact (survives (v i) (hv i) (A r) (A (r+1)) (A r) hlt.1 hlt.2 (by simp)).asymm
    (survives (v i) (hv i) (A (r+1)) (A r) (A (r+1)) hlt'.1 hlt'.2 (by simp))

def H1 : Prop :=
  ∀(m:ℕ), 5 ≤ m → ∀(G:SimpleGraph (Fin m)) (w:Fin 3 → Fin m → ℕ),
  (∀i g, 0 < w i g) →
  (∀i j:Fin 3, i≠j → ∃g h:Fin m, w i g * w j h≠w i h * w j g) →
  (∃v a b:Fin m, a≠b∧G.Adj v a∧G.Adj v b) →
  (∃I:Finset (Fin m), 3 ≤ I.card∧∀u∈I, ∀v∈I, ¬ G.Adj u v) →
  (¬ ∃I:Finset (Fin m), 3 ≤ I.card∧(∀u∈I, ∀v∈I, ¬ G.Adj u v) ∧
   ∀u∉I, ∀v∈I, G.Adj u v) →
  (¬ ∃x y z:Fin m, x≠y∧x≠z∧y≠z ∧
   ∀u, u≠x → u≠y → u≠z → G.Adj u x∧G.Adj u y∧G.Adj u z) →
  (¬ ∃U:Finset (Fin m), ∀P:Fin 3 → Finset (Fin m),
   (∀i, P i ⊆ U∧(P i).card≤1) →
   (∀i j, i≠j → Disjoint (P i) (P j)) →
   ∃A:Fin 3 → Finset (Fin m), IsFeasible G A∧IsMaximal G A ∧
     ∀i, P i ⊆ A i∧A i ⊆ U∧(A i).card≤2) →
  (¬ ∃B:Fin 3 → Fin 3 → Finset (Fin m), ∀r:Fin 3,
   IsFeasible G (B r)∧IsMaximal G (B r) ∧
   (∀j, ∃g∈B j j, (B j j).erase g ⊆ B r j∧(j≠r → g∉B r j)) ∧
   ∀(i j k:Fin 3), j≠r →
     B r j = ∅ ∨ ∃g∈B r j,
       (∑ h∈(B r j).erase g, (w i h:ℝ)) ≤ ∑ h∈B r k, (w i h:ℝ)) →
  (∀i, ∃A:Fin 3 → Finset (Fin m), IsFeasible G A∧IsMaximal G A ∧
   IsEF1 (fun _ g => (w i g:ℝ)) A) →
  (∀(i:Fin 3) (A:Fin 3 → Finset (Fin m)), IsFeasible G A → IsMaximal G A →
   IsEF1 (fun _ g => (w i g:ℝ)) A →
   (∀s, (A s).Nonempty)∧∃r:Fin 3, 2 ≤ (A r).card∧∀j:Fin 3, j≠i →
     ∀s:Fin 3, s≠r → ∀g∈A r,
       (∑ h∈A s, (w j h:ℝ)) < ∑ h∈(A r).erase g, (w j h:ℝ)) →
  (∃c:Fin m → Bool, ∀u v, G.Adj u v → c u≠c v) →
  let valid := fun A => IsFeasible G A∧IsMaximal G A
  let covered := fun A:Fin 3 → Finset (Fin m) => ∀r, ∃i, ∀j, A j = ∅ ∨
   ∃g∈A j, (∑ y∈(A j).erase g, (w i y:ℝ)) ≤ ∑ y∈A r, (w i y:ℝ)
  let step := fun A B:Fin 3 → Finset (Fin m) => ∀i,
   (A i \ B i).card≤1∧(B i \ A i).card≤1
  (∀A, valid A → covered A →
   ¬ Relation.ReflTransGen (fun X Y => step X Y∧valid Y∧covered Y)
     A (fun i => A (i + 1))) →
  (¬ ∃A, valid A∧covered A∧Relation.ReflTransGen (fun X Y => step X Y∧valid Y) A (fun i => A (i + 1))) →
  ∃B, IsFeasible G B∧IsMaximal G B∧IsEF1 (fun i g => (w i g:ℝ)) B

def H2 : Prop :=
  ∀(m:ℕ), 5 ≤ m → ∀(G:SimpleGraph (Fin m)) (w:Fin 3 → Fin m → ℕ),
  (∀i g, 0 < w i g) →
  (∀i j:Fin 3, i≠j → ∃g h:Fin m, w i g * w j h≠w i h * w j g) →
  (∃v a b:Fin m, a≠b∧G.Adj v a∧G.Adj v b) →
  (∃I:Finset (Fin m), 3 ≤ I.card∧∀u∈I, ∀v∈I, ¬ G.Adj u v) →
  (¬ ∃I:Finset (Fin m), 3 ≤ I.card∧(∀u∈I, ∀v∈I, ¬ G.Adj u v) ∧
   ∀u∉I, ∀v∈I, G.Adj u v) →
  (¬ ∃x y z:Fin m, x≠y∧x≠z∧y≠z ∧
   ∀u, u≠x → u≠y → u≠z → G.Adj u x∧G.Adj u y∧G.Adj u z) →
  (¬ ∃U:Finset (Fin m), ∀P:Fin 3 → Finset (Fin m),
   (∀i, P i ⊆ U∧(P i).card≤1) →
   (∀i j, i≠j → Disjoint (P i) (P j)) →
   ∃A:Fin 3 → Finset (Fin m), IsFeasible G A∧IsMaximal G A ∧
     ∀i, P i ⊆ A i∧A i ⊆ U∧(A i).card≤2) →
  (¬ ∃B:Fin 3 → Fin 3 → Finset (Fin m), ∀r:Fin 3,
   IsFeasible G (B r)∧IsMaximal G (B r) ∧
   (∀j, ∃g∈B j j, (B j j).erase g ⊆ B r j∧(j≠r → g∉B r j)) ∧
   ∀(i j k:Fin 3), j≠r →
     B r j = ∅ ∨ ∃g∈B r j,
       (∑ h∈(B r j).erase g, (w i h:ℝ)) ≤ ∑ h∈B r k, (w i h:ℝ)) →
  (∀i, ∃A:Fin 3 → Finset (Fin m), IsFeasible G A∧IsMaximal G A ∧
   IsEF1 (fun _ g => (w i g:ℝ)) A) →
  (∀(i:Fin 3) (A:Fin 3 → Finset (Fin m)), IsFeasible G A → IsMaximal G A →
   IsEF1 (fun _ g => (w i g:ℝ)) A →
   (∀s, (A s).Nonempty)∧∃r:Fin 3, 2 ≤ (A r).card∧∀j:Fin 3, j≠i →
     ∀s:Fin 3, s≠r → ∀g∈A r,
       (∑ h∈A s, (w j h:ℝ)) < ∑ h∈(A r).erase g, (w j h:ℝ)) →
  (∃c:Fin m → Bool, ∀u v, G.Adj u v → c u≠c v) →
  let valid := fun A => IsFeasible G A∧IsMaximal G A
  let covered := fun A:Fin 3 → Finset (Fin m) => ∀r, ∃i, ∀j, A j = ∅ ∨
   ∃g∈A j, (∑ y∈(A j).erase g, (w i y:ℝ)) ≤ ∑ y∈A r, (w i y:ℝ)
  let step := fun A B:Fin 3 → Finset (Fin m) => ∀i,
   (A i \ B i).card≤1∧(B i \ A i).card≤1
  (∀A, valid A → covered A →
   ¬ Relation.ReflTransGen (fun X Y => step X Y∧valid Y∧covered Y)
     A (fun i => A (i + 1))) →
  (∃A, valid A∧covered A∧Relation.ReflTransGen (fun X Y => step X Y∧valid Y) A (fun i => A (i + 1))) →
  ∃B, IsFeasible G B∧IsMaximal G B∧IsEF1 (fun i g => (w i g:ℝ)) B

theorem main : H1 → H2 → OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2_H2_R1.H1 := by
  intro h₁ h₂ m hm G w hw hnp hd hi hni htr hU hB hbal hrig hbi
  by_contra hn
  let v := fun i g => (w i g : ℝ)
  have hv : ∀ i g, 0 ≤ v i g := fun i g => Nat.cast_nonneg _
  have sep := path_barrier G v hv hn
  have left := h₁ m hm G w hw hnp hd hi hni htr hU hB hbal hrig hbi sep
  have right := h₂ m hm G w hw hnp hd hi hni htr hU hB hbal hrig hbi sep
  exact hn (left fun h => hn (right h))

end OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2_H2_R1_H1_R1
