import OMAReductions.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2_H2_R1

-- Reduction maximal-ef1-allocation-three-agents-conflict-graphs.R2.H2.R1.H2.R1 of step maximal-ef1-allocation-three-agents-conflict-graphs.R2.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
Two valuation profiles suffice to produce an obstruction to a failed matching.

A position is acceptable to a profile if it is worth at least what remains
after a suitable single deletion from each nonempty rival bundle.
For a maximal partition, mark X when one profile accepts both alternatives
and the other profile accepts X. Put D X Y for either alternative Y.
If no fair permutation exists, the other profile and the third agent must
both accept only X. In particular the third agent strictly values every
one-good deletion from X above Y. This common strict comparison across
different partitions is the key to eliminating the third valuation.

Both open hypotheses concern just two profiles of positive integers.
H1 seeks a cycle of containments when a marked pair of goods occurs.
H2 allows cancellation by counting goods across many demands. In this
case a minimal marked bundle also gives a purely graph-theoretic obstacle
to moving one good. The hypotheses need no assumptions about a third
profile or about additivity of a ranking on the marked bundles.

The five-good case and a class of graphs given by separated groups are
settled constructively below. The order of the groups is arbitrary.
The proof uses the comparison lemmas from R2 and the round-robin and
envy-order lemmas from R2.H2.R1 (credited to @MonMothma1ABY).
-/
namespace OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2_H2_R1_H2_R1
open OMA.S_maximal_ef1_allocation_three_agents_conflict_graphs
  (IsFeasible IsMaximal IsEF1)
open OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2
  (weak_comparison forced_position)
open OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2_H2_R1
  (ef1_het_iff_nat round_robin_three fin3_cover envy_cycle_elim_three)

/-- When some forced bundle has two goods, find a nonempty family of lower bundles
closed under taking a successor. A successor covers all but one good of the
corresponding upper bundle. The two profiles are indexed by Bool. -/
def H1 : Prop :=
  ∀ (m : ℕ), 6 ≤ m → ∀ G : SimpleGraph (Fin m),
    (¬ ∃ c : Fin m → Bool, ∀ u v, G.Adj u v → c u ≠ c v) →
    (∃ c : Fin m → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v) →
    (∃ I : Finset (Fin m), 3 ≤ I.card ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
    (¬ ∃ P : Finset (Finset (Fin m)),
      (∀ S ∈ P, S.card ≤ 3 ∨ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧
      (∀ S ∈ P, ∀ T ∈ P, S ≠ T → ∀ u ∈ S, ∀ v ∈ T, u ≠ v ∧ ¬ G.Adj u v) ∧
      ∀ u, (∀ S ∈ P, u ∉ S) → ∃ S ∈ P, 3 ≤ S.card ∧ ∀ v ∈ S, G.Adj u v) →
    ∀ w : Bool → Fin m → ℕ, (∀ b g, 0 < w b g) →
    ∀ R : Bool → (Fin 3 → Finset (Fin m)) → Fin 3 → Prop,
    (∀ b A x, R b A x ↔ ∀ y, A y = ∅ ∨ ∃ g ∈ A y,
      (∑ t ∈ (A y).erase g, w b t) ≤ ∑ t ∈ A x, w b t) →
    (∀ b, ∃ A, IsFeasible G A ∧ IsMaximal G A ∧ ∀ x, R b A x) →
    (∀ b A x, IsFeasible G A → IsMaximal G A → (∀ y, y ≠ x → R b A y) →
      R (!b) A x → ∀ y, R (!b) A y → y = x) →
    ∀ D : Finset (Fin m) → Finset (Fin m) → Prop,
    (∀ X Y, D X Y ↔ ∃ (b : Bool) (A : Fin 3 → Finset (Fin m)) (x y : Fin 3),
      IsFeasible G A ∧ IsMaximal G A ∧ y ≠ x ∧ (∀ z, z ≠ x → R b A z) ∧
      R (!b) A x ∧ A x = X ∧ A y = Y) →
    (∃ X Y, D X Y ∧ X.card = 2) →
    ∃ C : Finset (Finset (Fin m)), C.Nonempty ∧
      ∀ Y ∈ C, ∃ X, D X Y ∧ ∃ g ∈ X, ∃ Z ∈ C, X.erase g ⊆ Z

/-- With only larger forced bundles, find a finite list of demands, allowing
repetition. After one deletion per upper bundle, the lower bundles collectively
contain at least as many copies of every good. -/
def H2 : Prop :=
  ∀ (m : ℕ), 6 ≤ m → ∀ G : SimpleGraph (Fin m),
    (¬ ∃ c : Fin m → Bool, ∀ u v, G.Adj u v → c u ≠ c v) →
    (∃ c : Fin m → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v) →
    (∃ I : Finset (Fin m), 3 ≤ I.card ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
    (¬ ∃ P : Finset (Finset (Fin m)),
      (∀ S ∈ P, S.card ≤ 3 ∨ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧
      (∀ S ∈ P, ∀ T ∈ P, S ≠ T → ∀ u ∈ S, ∀ v ∈ T, u ≠ v ∧ ¬ G.Adj u v) ∧
      ∀ u, (∀ S ∈ P, u ∉ S) → ∃ S ∈ P, 3 ≤ S.card ∧ ∀ v ∈ S, G.Adj u v) →
    ∀ w : Bool → Fin m → ℕ, (∀ b g, 0 < w b g) →
    ∀ R : Bool → (Fin 3 → Finset (Fin m)) → Fin 3 → Prop,
    (∀ b A x, R b A x ↔ ∀ y, A y = ∅ ∨ ∃ g ∈ A y,
      (∑ t ∈ (A y).erase g, w b t) ≤ ∑ t ∈ A x, w b t) →
    (∀ b, ∃ A, IsFeasible G A ∧ IsMaximal G A ∧ ∀ x, R b A x) →
    (∀ b A x, IsFeasible G A → IsMaximal G A → (∀ y, y ≠ x → R b A y) →
      R (!b) A x → ∀ y, R (!b) A y → y = x) →
    ∀ D : Finset (Fin m) → Finset (Fin m) → Prop,
    (∀ X Y, D X Y ↔ ∃ (b : Bool) (A : Fin 3 → Finset (Fin m)) (x y : Fin 3),
      IsFeasible G A ∧ IsMaximal G A ∧ y ≠ x ∧ (∀ z, z ≠ x → R b A z) ∧
      R (!b) A x ∧ A x = X ∧ A y = Y) →
    (∀ X Y, D X Y → 3 ≤ X.card) →
    (∃ (A : Fin 3 → Finset (Fin m)) (x y : Fin 3),
      IsFeasible G A ∧ IsMaximal G A ∧ 3 ≤ (A x).card ∧ y ≠ x ∧
      ∀ g ∈ A x, ¬ ∃ B, IsFeasible G B ∧ IsMaximal G B ∧
        B x = (A x).erase g ∧ B y = insert g (A y) ∧
        ∀ z, z ≠ x → z ≠ y → B z = A z) →
    ∃ n : ℕ, 0 < n ∧ ∃ (X Y : Fin n → Finset (Fin m)) (g : Fin n → Fin m),
      (∀ j, D (X j) (Y j) ∧ g j ∈ X j) ∧
      ∀ a, (Finset.univ.filter (fun j => a ∈ (X j).erase (g j))).card ≤
        (Finset.univ.filter (fun j => a ∈ Y j)).card

/-- A round of picks covers the new group. If a group of at most three goods
placed two in one bundle, positivity and EF1 would require at least four goods. -/
lemma order_block {m : ℕ} (G : SimpleGraph (Fin m)) (w : Fin 3 → Fin m → ℕ)
    (hw : ∀ i g, 0 < w i g) (S : Finset (Fin m))
    (small : S.card ≤ 3 ∨ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) :
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧
      (∀ i, A i ⊆ S) ∧ (∀ g ∈ S, ∃ i, g ∈ A i) ∧
      (3 ≤ S.card → ∀ i, (A i).Nonempty) ∧
      (∀ i j, i ≤ j → ∑ h ∈ A j, w i h ≤ ∑ h ∈ A i, w i h) ∧
      (∀ i j, A j = ∅ ∨ ∃ g ∈ A j, ∑ h ∈ (A j).erase g, w i h ≤ ∑ h ∈ A i, w i h) := by
  obtain ⟨A,hd,hs,hc,hn,he,hl⟩ := round_robin_three w S.card S rfl
  have ef (i j : Fin 3) : A j = ∅ ∨ ∃ g ∈ A j,
      ∑ h ∈ (A j).erase g, w i h ≤ ∑ h ∈ A i, w i h := by
    rcases lt_or_ge j i with h | h
    · exact hl i j h
    rcases (A j).eq_empty_or_nonempty with e | ⟨g,hg⟩
    · exact .inl e
    exact .inr ⟨g,hg,(Finset.sum_le_sum_of_subset (Finset.erase_subset g (A j))).trans (he i j h)⟩
  refine ⟨A, ⟨hd, ?_⟩,hs,hc,hn,he,ef⟩
  intro i u hu v hv huv
  rcases small with hsmall | hind
  · have large : 1 < (A i).card := Finset.one_lt_card.mpr ⟨u,hu,v,hv,huv.ne⟩
    have pos (j : Fin 3) : 0 < (A j).card := by
      apply Finset.card_pos.mpr
      rcases ef j i with em | ⟨g,hg,h⟩
      · exact (Finset.nonempty_iff_ne_empty.mp ⟨u,hu⟩ em).elim
      have hc' := Finset.card_erase_of_mem hg
      obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < ((A i).erase g).card by omega)
      have hpos := lt_of_lt_of_le (hw j t)
        ((Finset.single_le_sum (f := w j) (fun _ _ => Nat.zero_le _) ht).trans h)
      exact Finset.nonempty_iff_ne_empty.mpr (fun e => by simp [e] at hpos)
    have bound : (∑ j, (A j).card) ≤ 3 := by
      rw [← Finset.card_biUnion (s := Finset.univ) (t := A) (fun i _ j _ h => hd i j h)]
      exact (Finset.card_le_card (Finset.biUnion_subset.mpr (fun j _ => hs j))).trans hsmall
    rw [Fin.sum_univ_three] at bound
    have h0 := pos 0
    have h1 := pos 1
    have h2 := pos 2
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl <;> omega
  · exact hind u (hs i hu) v (hs i hv) huv

/-- Order the agents after permuting the old bundles to eliminate envy cycles.
The permutation q records each agent's rank in that order. -/
lemma order_old {m : ℕ} (G : SimpleGraph (Fin m)) (w : Fin 3 → Fin m → ℕ)
    (A : Fin 3 → Finset (Fin m)) (hf : IsFeasible G A)
    (he : IsEF1 (fun i g => (w i g : ℝ)) A) :
    ∃ p q : Equiv.Perm (Fin 3),
      (∀ i j, A (p j) = ∅ ∨ ∃ g ∈ A (p j),
        ∑ h ∈ (A (p j)).erase g, w i h ≤ ∑ h ∈ A (p i), w i h) ∧
      ∀ i j, q j < q i → ∑ h ∈ A (p j), w i h ≤ ∑ h ∈ A (p i), w i h := by
  obtain ⟨p,x,y,z,hxy,hxz,hyz,_,he',h0,h1⟩ := envy_cycle_elim_three G w A hf he
  let l : Fin 3 → Fin 3 := ![x,y,z]
  have hin : Function.Injective l := by
    intro i j e
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact (hxy e).elim | exact (hxz e).elim | exact (hyz e).elim |
        exact (hxy e.symm).elim | exact (hxz e.symm).elim | exact (hyz e.symm).elim
  let b := Equiv.ofBijective l (Finite.injective_iff_bijective.mp hin)
  refine ⟨p,b.symm,(ef1_het_iff_nat w _).mp he',?_⟩
  intro i j
  obtain ⟨u,rfl⟩ := b.surjective i
  obtain ⟨t,rfl⟩ := b.surjective j
  rw [b.symm_apply_apply, b.symm_apply_apply]
  change t < u → ∑ h ∈ A (p (l t)), w (l u) h ≤ ∑ h ∈ A (p (l u)), w (l u) h
  intro h
  fin_cases u <;> fin_cases t <;> first | exact h0 _ | exact h1 | exfalso; revert h; decide

/-- A weak comparison on one part and a one-deletion comparison on the other
part combine to give a one-deletion comparison on the union. -/
lemma combine_comparisons {m : ℕ} (w : Fin m → ℕ) (X Y R S : Finset (Fin m))
    (hown : Disjoint X R) (hother : Disjoint Y S)
    (weak : ∑ g ∈ Y, w g ≤ ∑ g ∈ X, w g)
    (ef : S = ∅ ∨ ∃ g ∈ S, ∑ h ∈ S.erase g, w h ≤ ∑ h ∈ R, w h) :
    Y ∪ S = ∅ ∨ ∃ g ∈ Y ∪ S,
      ∑ h ∈ (Y ∪ S).erase g, w h ≤ ∑ h ∈ X ∪ R, w h := by
  rw [Finset.sum_union hown]
  rcases ef with e | ⟨g,hg,h⟩
  · rw [e,Finset.union_empty]
    rcases Y.eq_empty_or_nonempty with e | ⟨a,ha⟩
    · exact .inl e
    exact .inr ⟨a,ha,(Finset.sum_le_sum_of_subset (Finset.erase_subset a Y)).trans
      (weak.trans (Nat.le_add_right _ _))⟩
  refine .inr ⟨g, Finset.mem_union_right _ hg, ?_⟩
  have hsub : (Y ∪ S).erase g ⊆ Y ∪ S.erase g := by
    intro u hu
    obtain ⟨hne,hu⟩ := Finset.mem_erase.mp hu
    rcases Finset.mem_union.mp hu with h | h
    · exact Finset.mem_union_left _ h
    exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne,h⟩)
  apply (Finset.sum_le_sum_of_subset hsub).trans
  rw [Finset.sum_union (hother.mono_right (Finset.erase_subset g S))]
  exact Nat.add_le_add weak h

/-- Earlier agents do not envy later ones on the new group. Later agents
do not envy earlier ones on the old allocation. For each ordered pair,
one of the two comparisons therefore needs no deletion. -/
lemma attach_block {m : ℕ} (G : SimpleGraph (Fin m)) (w : Fin 3 → Fin m → ℕ)
    (hw : ∀ i g, 0 < w i g) (A : Fin 3 → Finset (Fin m))
    (hf : IsFeasible G A) (he : IsEF1 (fun i g => (w i g : ℝ)) A)
    (S : Finset (Fin m)) (small : S.card ≤ 3 ∨ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
    (sep : ∀ i, ∀ u ∈ A i, ∀ v ∈ S, u ≠ v ∧ ¬ G.Adj u v) :
    ∃ (p : Equiv.Perm (Fin 3)) (B : Fin 3 → Finset (Fin m)),
      (∀ i, B i ⊆ S) ∧ (∀ g ∈ S, ∃ i, g ∈ B i) ∧
      (3 ≤ S.card → ∀ i, (B i).Nonempty) ∧
      IsFeasible G (fun i => A (p i) ∪ B i) ∧
      IsEF1 (fun i g => (w i g : ℝ)) (fun i => A (p i) ∪ B i) := by
  obtain ⟨p,q,old,ordered⟩ := order_old G w A hf he
  obtain ⟨C,hfC,hs,hc,hn,early,allC⟩ := order_block G (fun i => w (q.symm i))
    (fun i => hw (q.symm i)) S small
  let B := fun i => C (q i)
  have hdis (i j : Fin 3) : Disjoint (A (p i)) (B j) :=
    Finset.disjoint_left.mpr (fun u h k => (sep _ u h u (hs (q j) k)).1 rfl)
  refine ⟨p,B,fun i => hs (q i),?_,fun h i => hn h (q i),⟨?_,?_⟩,?_⟩
  · intro g hg
    obtain ⟨k,hk⟩ := hc g hg
    exact ⟨q.symm k, by simpa [B] using hk⟩
  · intro i j hij
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hf.1 _ _ (p.injective.ne hij),hdis i j⟩,
        Finset.disjoint_union_right.mpr ⟨(hdis j i).symm,hfC.1 _ _ (q.injective.ne hij)⟩⟩
  · intro i u hu v hv
    rcases Finset.mem_union.mp hu with h | h <;> rcases Finset.mem_union.mp hv with k | k
    · exact hf.2 _ _ h _ k
    · exact (sep _ _ h _ (hs _ k)).2
    · exact fun huv => (sep _ _ k _ (hs _ h)).2 huv.symm
    · exact hfC.2 _ _ h _ k
  · apply (ef1_het_iff_nat w _).mpr
    intro i j
    rcases lt_or_ge (q j) (q i) with h | h
    · have hC := allC (q i) (q j)
      rw [q.symm_apply_apply] at hC
      exact combine_comparisons (w i) _ _ _ _ (hdis i i) (hdis j j) (ordered i j h) hC
    · have hC := early (q i) (q j) h
      rw [q.symm_apply_apply] at hC
      rw [Finset.union_comm (A (p j)),Finset.union_comm (A (p i))]
      exact combine_comparisons (w i) _ _ _ _ (hdis i i).symm (hdis j j).symm hC (old i j)

/-- Keep track of coverage and of every group that meets all three bundles
as groups are added and entire bundles are permuted. -/
lemma build_blocks {m : ℕ} (G : SimpleGraph (Fin m)) (w : Fin 3 → Fin m → ℕ)
    (hw : ∀ i g, 0 < w i g) (P : Finset (Finset (Fin m)))
    (small : ∀ S ∈ P, S.card ≤ 3 ∨ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
    (sep : ∀ S ∈ P, ∀ T ∈ P, S ≠ T →
      ∀ u ∈ S, ∀ v ∈ T, u ≠ v ∧ ¬ G.Adj u v) :
    ∃ A, IsFeasible G A ∧ IsEF1 (fun i g => (w i g : ℝ)) A ∧
      (∀ i, ∀ g ∈ A i, ∃ S ∈ P, g ∈ S) ∧
      (∀ S ∈ P, ∀ g ∈ S, ∃ i, g ∈ A i) ∧
      ∀ S ∈ P, 3 ≤ S.card → ∀ i, ∃ g ∈ A i, g ∈ S := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ∅,⟨by simp, by simp⟩,fun _ _ => .inl rfl,by simp,by simp,by simp⟩
  | @insert S P hS ih =>
    have into {U} (h : U ∈ P) : U ∈ insert S P := Finset.mem_insert_of_mem h
    have here := Finset.mem_insert_self S P
    obtain ⟨A,hf,he,hsub,hcov,hblock⟩ := ih (fun _ h => small _ (into h))
      (fun _ h _ k => sep _ (into h) _ (into k))
    have hsep (i) (u) (hu : u ∈ A i) (v) (hv : v ∈ S) : u ≠ v ∧ ¬ G.Adj u v := by
      obtain ⟨U,hU,hu'⟩ := hsub i u hu
      exact sep U (into hU) S here (fun e => hS (e ▸ hU)) u hu' v hv
    obtain ⟨p,B,hb,allB,neB,hf',he'⟩ := attach_block G w hw A hf he S (small S here) hsep
    refine ⟨fun i => A (p i) ∪ B i,hf',he',?_,?_,?_⟩
    · intro i g hg
      rcases Finset.mem_union.mp hg with ha | ha
      · obtain ⟨U,hU,hg'⟩ := hsub _ g ha
        exact ⟨U,into hU,hg'⟩
      exact ⟨S,here,hb _ ha⟩
    · intro U hU g hg
      rcases Finset.mem_insert.mp hU with rfl | hU'
      · obtain ⟨i,hi⟩ := allB g hg
        exact ⟨i,Finset.mem_union_right _ hi⟩
      obtain ⟨i,hi⟩ := hcov U hU' g hg
      obtain ⟨j,rfl⟩ := p.surjective i
      exact ⟨j,Finset.mem_union_left _ hi⟩
    · intro U hU hcard i
      rcases Finset.mem_insert.mp hU with rfl | hU'
      · obtain ⟨g,hg⟩ := neB hcard i
        exact ⟨g,Finset.mem_union_right _ hg,hb _ hg⟩
      obtain ⟨g,hg,hg'⟩ := hblock U hU' hcard (p i)
      exact ⟨g,Finset.mem_union_left _ hg,hg'⟩

/-- Every omitted vertex is adjacent to a whole group of size at least three,
so it has a neighbor in each bundle. -/
lemma from_blocks {m : ℕ} (G : SimpleGraph (Fin m)) (w : Fin 3 → Fin m → ℕ)
    (hw : ∀ i g, 0 < w i g) (P : Finset (Finset (Fin m)))
    (small : ∀ S ∈ P, S.card ≤ 3 ∨ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
    (sep : ∀ S ∈ P, ∀ T ∈ P, S ≠ T →
      ∀ u ∈ S, ∀ v ∈ T, u ≠ v ∧ ¬ G.Adj u v)
    (blocked : ∀ u, (∀ S ∈ P, u ∉ S) → ∃ S ∈ P, 3 ≤ S.card ∧ ∀ v ∈ S, G.Adj u v) :
    ∃ A, IsFeasible G A ∧ IsMaximal G A ∧ IsEF1 (fun i g => (w i g : ℝ)) A := by
  obtain ⟨A,hf,he,_,hc,hb⟩ := build_blocks G w hw P small sep
  refine ⟨A,hf,?_,he⟩
  intro u hu i
  have hout (S) (hs : S ∈ P) : u ∉ S := by
    intro h
    obtain ⟨j,hj⟩ := hc S hs u h
    exact hu j hj
  obtain ⟨S,hs,hl,hadj⟩ := blocked u hout
  obtain ⟨g,hg,hit⟩ := hb S hs hl i
  exact ⟨g,hg,hadj g hit⟩

/-- Maximize the total value of three distinct initial picks. A unilateral
replacement shows that everyone prefers their pick to any unpicked good. -/
lemma first_seeds {m : ℕ} (hm : 3 ≤ m) (v : Fin 3 → Fin m → ℝ) :
    ∃ p : Fin 3 → Fin m, Function.Injective p ∧
      ∀ u, (∀ i, u ≠ p i) → ∀ i, v i u ≤ v i (p i) := by
  classical
  let T := Finset.univ.filter (fun p : Fin 3 → Fin m => Function.Injective p)
  have hT : T.Nonempty :=
    ⟨Fin.castLEEmb hm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Fin.castLEEmb hm).injective⟩⟩
  obtain ⟨p, hp, best⟩ := Finset.exists_max_image T (fun q => ∑ i, v i (q i)) hT
  have hin := (Finset.mem_filter.mp hp).2
  refine ⟨p,hin,?_⟩
  intro u hu i
  let q := fun j => if j = i then u else p j
  have hq : Function.Injective q := by
    intro a b hab
    dsimp only [q] at hab
    split at hab <;> split at hab
    · exact ‹a = i›.trans ‹b = i›.symm
    · exact (hu b hab).elim
    · exact (hu a hab.symm).elim
    · exact hin hab
  have h := best q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
  have he : ∑ j ∈ Finset.univ.erase i, v j (q j) = ∑ j ∈ Finset.univ.erase i, v j (p j) := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [show q j = p j from if_neg (Finset.mem_erase.mp hj).1]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => v j (p j)) (Finset.mem_univ i), he] at h
  simpa only [q, if_true] using (le_of_add_le_add_right h)

/-- Give at most one extra good to each agent. Erasing the initial pick
from any rival bundle leaves at most the value of one's own initial pick. -/
lemma place_extras {m : ℕ} (G : SimpleGraph (Fin m)) (v : Fin 3 → Fin m → ℝ)
    (hv : ∀ i g, 0 ≤ v i g)
    (p : Fin 3 → Fin m) (hp : Function.Injective p)
    (T : Finset (Fin m)) (f : Fin m → Fin 3)
    (ht : ∀ u ∈ T, ∀ i, u ≠ p i)
    (hf : Set.InjOn f T)
    (ha : ∀ u ∈ T, ¬ G.Adj u (p (f u)))
    (hb : ∀ u ∈ T, ∀ i, v i u ≤ v i (p i))
    (hc : ∀ u, (∀ i, u ≠ p i) → u ∉ T → ∀ i, G.Adj u (p i) ∨
       ∃ a ∈ T, f a = i ∧ G.Adj u a) :
    ∃ A, IsFeasible G A ∧ IsMaximal G A ∧ IsEF1 v A := by
  classical
  let A := fun i => insert (p i) (T.filter (fun u => f u = i))
  have mem (i : Fin 3) (u : Fin m) : u ∈ A i ↔ u = p i ∨ u ∈ T ∧ f u = i := by
    simp [A]
  have single (i : Fin 3) (u : Fin m) (hu : u ∈ (A i).erase (p i)) :
      u ∈ T ∧ f u = i :=
    ((mem _ _).mp (Finset.mem_of_mem_erase hu)).resolve_left (Finset.mem_erase.mp hu).1
  refine ⟨A, ⟨?_,?_⟩, ?_, ?_⟩
  · intro i j hij
    refine Finset.disjoint_left.mpr ?_
    intro u hi hj
    rcases (mem i u).mp hi with h | ⟨h, e⟩ <;>
      rcases (mem j u).mp hj with k | ⟨k, d⟩
    · exact hij (hp (h.symm.trans k))
    · exact ht u k i h
    · exact ht u h j k
    · exact hij (e.symm.trans d)
  · intro i u hu w hw
    rcases (mem i u).mp hu with h | ⟨h, e⟩ <;>
      rcases (mem i w).mp hw with k | ⟨k, d⟩
    · rw [h,k]
      exact G.loopless.irrefl _
    · rw [h,← d]
      exact fun h' => ha _ k h'.symm
    · rw [k,← e]
      exact ha _ h
    · rw [hf h k (e.trans d.symm)]
      exact G.loopless.irrefl _
  · intro u hu i
    have h0 : ∀ j, u ≠ p j := fun j h => hu j ((mem _ _).mpr (.inl h))
    have h1 : u ∉ T := fun h => hu (f u) ((mem _ _).mpr (.inr ⟨h,rfl⟩))
    rcases hc u h0 h1 i with h | ⟨a,h,e,d⟩
    · exact ⟨p i, (mem _ _).mpr (.inl rfl), h⟩
    · exact ⟨a, (mem _ _).mpr (.inr ⟨h,e⟩), d⟩
  · intro i j
    refine Or.inr ⟨p j, (mem _ _).mpr (.inl rfl), ?_⟩
    have lo : v i (p i) ≤ ∑ t ∈ A i, v i t :=
      Finset.single_le_sum (f := v i) (fun t _ => hv i t) ((mem _ _).mpr (.inl rfl))
    apply le_trans _ lo
    rcases ((A j).erase (p j)).eq_empty_or_nonempty with e | ⟨u,hu⟩
    · simpa [e] using hv i (p i)
    have h := single j u hu
    have he : (A j).erase (p j) = {u} := by
      apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hu)
      intro t ht'
      have k := single j t ht'
      exact Finset.mem_singleton.mpr (hf k.1 h.1 (k.2.trans h.2.symm))
    rw [he, Finset.sum_singleton]
    exact hb u h.1 i

/-- Replace c's initial pick by the preferred extra u and give t to a.
The omitted pick sees the new pick u, the extra t, and the unchanged
initial pick in the third bundle. -/
lemma replace_seed {m : ℕ} (G : SimpleGraph (Fin m)) (v : Fin 3 → Fin m → ℝ)
    (hv : ∀ i g, 0 ≤ v i g)
    (p : Fin 3 → Fin m) (hp : Function.Injective p)
    (best : ∀ u, (∀ i, u ≠ p i) → ∀ i, v i u ≤ v i (p i))
    (a c : Fin 3) (hac : a ≠ c) (u t : Fin m)
    (hu : ∀ i, u ≠ p i) (ht : ∀ i, t ≠ p i) (hne : t ≠ u)
    (hcover : ∀ g, (∀ i, g ≠ p i) → g = u ∨ g = t)
    (hfit : ¬ G.Adj t (p a))
    (hcu : G.Adj (p c) u) (hct : G.Adj (p c) t)
    (hcross : ∀ j, j ≠ a → j ≠ c → G.Adj (p c) (p j))
    (hc : v c t ≤ v c u) :
    ∃ A, IsFeasible G A ∧ IsMaximal G A ∧ IsEF1 v A := by
  let q := fun i => if i = c then u else p i
  have ec : q c = u := if_pos rfl
  have eq (j : Fin 3) (h : j ≠ c) : q j = p j := if_neg h
  have hq : Function.Injective q := by
    intro i j h
    by_cases hi : i = c <;> by_cases hj : j = c
    · exact hi.trans hj.symm
    · rw [hi,ec,eq j hj] at h
      exact (hu _ h).elim
    · rw [hj,ec,eq i hi] at h
      exact (hu _ h.symm).elim
    · rw [eq i hi,eq j hj] at h
      exact hp h
  apply place_extras G v hv q hq {t} (fun _ => a)
  · intro g hg i
    rw [Finset.mem_singleton.mp hg]
    by_cases h : i = c
    · rw [h,ec]
      exact hne
    · rw [eq _ h]
      exact ht i
  · intro x hx y hy _
    exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
  · intro g hg
    rw [Finset.mem_singleton.mp hg,eq a hac]
    exact hfit
  · intro g hg i
    rw [Finset.mem_singleton.mp hg]
    by_cases h : i = c
    · rw [h,ec]
      exact hc
    · rw [eq _ h]
      exact best t ht i
  · intro g hgn hgt i
    have eg : g = p c := by
      by_contra h
      have hold (j : Fin 3) : g ≠ p j := by
        by_cases hj : j = c
        · rwa [hj]
        · rw [← eq j hj]
          exact hgn j
      rcases hcover g hold with e | e
      · exact hgn c (e.trans ec.symm)
      · exact hgt (Finset.mem_singleton.mpr e)
    rw [eg]
    by_cases hi : i = c
    · rw [hi,ec]
      exact .inl hcu
    by_cases ia : i = a
    · exact .inr ⟨t, Finset.mem_singleton_self _, ia.symm, hct⟩
    rw [eq _ hi]
    exact .inl (hcross i ia hi)

/-- The complement of an independent triple in a non-bipartite graph on
five vertices must contain an edge. -/
lemma complementary_edge {m : ℕ} (G : SimpleGraph (Fin m))
    (odd : ¬ ∃ c : Fin m → Bool, ∀ u v, G.Adj u v → c u ≠ c v)
    (p : Fin 3 → Fin m) (a c : Fin 3) (hac : a ≠ c)
    (u t : Fin m) (cover : ∀ g, (∀ i, g ≠ p i) → g = u ∨ g = t)
    (hu : ¬ G.Adj u (p a)) (ht : ¬ G.Adj t (p a)) (hut : ¬ G.Adj u t) :
    ∀ j, j ≠ a → j ≠ c → G.Adj (p c) (p j) := by
  classical
  intro j hja hjc
  by_contra h
  let C := fun g => decide (g = p c ∨ g = p j)
  have alt (g) (hg : C g = false) : g = p a ∨ g = u ∨ g = t := by
    by_cases e : g = p a
    · exact .inl e
    refine .inr (cover g ?_)
    intro i hi
    have all3 : ∀ x y z i : Fin 3, x ≠ y → z ≠ x → z ≠ y → i = x ∨ i = y ∨ i = z := by
      decide
    rcases all3 a c j i hac hja hjc with h' | h' | h'
    · exact e (h' ▸ hi)
    · simp [C, hi, h'] at hg
    · simp [C, hi, h'] at hg
  apply odd
  refine ⟨C, ?_⟩
  intro x y hxy he
  have htu : ¬ G.Adj t u := fun h => hut h.symm
  have hpu : ¬ G.Adj (p a) u := fun h => hu h.symm
  have hpt : ¬ G.Adj (p a) t := fun h => ht h.symm
  have hj : ¬ G.Adj (p j) (p c) := fun k => h k.symm
  cases hx : C x with
  | false =>
    have hy := he.symm.trans hx
    rcases alt x hx with rfl | rfl | rfl <;> rcases alt y hy with rfl | rfl | rfl <;>
      first | exact (G.loopless.irrefl _ hxy) | contradiction
  | true =>
    have hy := he.symm.trans hx
    simp only [C,decide_eq_true_eq] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact (G.loopless.irrefl _ hxy) | contradiction

/-- If the selected extras do not yield a solution, another unassigned
good can be added to at least one of the current bundles. -/
lemma extra_witness {m : ℕ} (G : SimpleGraph (Fin m)) (v : Fin 3 → Fin m → ℝ)
    (hv : ∀ i g, 0 ≤ v i g)
    (no : ¬ ∃ A, IsFeasible G A ∧ IsMaximal G A ∧ IsEF1 v A)
    (p : Fin 3 → Fin m) (hp : Function.Injective p)
    (best : ∀ u, (∀ i, u ≠ p i) → ∀ i, v i u ≤ v i (p i))
    (T : Finset (Fin m)) (f : Fin m → Fin 3)
    (ht : ∀ u ∈ T, ∀ i, u ≠ p i)
    (hf : Set.InjOn f T)
    (ha : ∀ u ∈ T, ¬ G.Adj u (p (f u))) :
    ∃ g, (∀ i, g ≠ p i) ∧ g ∉ T ∧
      ∃ i, ¬ G.Adj g (p i) ∧ ∀ u ∈ T, f u = i → ¬ G.Adj g u := by
  classical
  by_contra hn
  apply no
  refine place_extras G v hv p hp T f ht hf ha (fun u h => best u (ht u h)) ?_
  intro g hg ht' i
  by_contra bad
  have h := not_or.mp bad
  exact hn ⟨g,hg,ht',i,h.1,fun u hu he hgu => h.2 ⟨u,hu,he,hgu⟩⟩

/-- After three distinct picks and two distinct extras, five goods are exhausted. -/
lemma five_covering {m : ℕ} (hm : m = 5) (p : Fin 3 → Fin m) (hp : Function.Injective p)
    (u t : Fin m) (hu : ∀ i, u ≠ p i) (ht : ∀ i, t ≠ p i) (htu : t ≠ u) :
    ∀ g, (∀ i, g ≠ p i) → g = u ∨ g = t := by
  let S := Finset.univ.image p
  have hcard : S.card = 3 := by
    unfold S
    rw [Finset.card_image_of_injective _ hp]
    simp
  have outside (g) (h : ∀ i, g ≠ p i) : g ∉ S := by
    intro hg
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp hg
    exact h i e.symm
  have he : insert t (insert u S) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [htu,outside t ht]),
      Finset.card_insert_of_notMem (outside u hu), hcard, Fintype.card_fin, hm]
  intro g hg
  have h : g ∈ insert t (insert u S) := he.symm ▸ Finset.mem_univ g
  simp only [Finset.mem_insert, outside g hg, or_false] at h
  exact h.symm

/-- Two extras must fit the same single position if assigning them to distinct
positions fails. Both are adjacent to the two remaining picks. The
complementary edge permits dropping one of those picks by replace_seed. -/
lemma five_nonbip {m : ℕ} (hm : m = 5)
    (G : SimpleGraph (Fin m)) (v : Fin 3 → Fin m → ℝ) (hv : ∀ i g, 0 ≤ v i g)
    (odd : ¬ ∃ c : Fin m → Bool, ∀ u v, G.Adj u v → c u ≠ c v) :
    ∃ A, IsFeasible G A ∧ IsMaximal G A ∧ IsEF1 v A := by
  classical
  by_contra no
  obtain ⟨p,hp,best⟩ := first_seeds (by omega : 3 ≤ m) v
  have grow := extra_witness G v hv no p hp best
  obtain ⟨u,hu,_,a,ha,_⟩ := grow ∅ (fun _ => 0) (by simp) (by simp) (by simp)
  obtain ⟨t,ht,hnt,b,hb,hbt⟩ := grow {u} (fun _ => a) (by simpa using hu)
    (by intro x hx y hy _; exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)
    (by simpa using ha)
  have hne : t ≠ u := fun e => hnt (Finset.mem_singleton.mpr e)
  have cover := five_covering hm p hp u t hu ht hne
  have same (i j : Fin 3) (hi : ¬ G.Adj u (p i)) (hj : ¬ G.Adj t (p j)) : i = j := by
    by_contra h
    let f := fun g => if g = u then i else j
    have hft : f t = j := if_neg hne
    have hfu : f u = i := if_pos rfl
    have hinj : Set.InjOn f (↑({u,t} : Finset (Fin m))) := by
      intro x hx y hy he
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | rfl | simp [f,hne,h,Ne.symm h] at he
    obtain ⟨g,hg,hg',_⟩ := grow {u,t} f (by simp [hu,ht]) hinj
      (by simp [hfu,hft,hi,hj])
    exact hg' (by simpa only [Finset.mem_insert, Finset.mem_singleton] using cover g hg)
  have e := same a b ha hb
  subst b
  have htu : ¬ G.Adj t u := hbt u (Finset.mem_singleton_self u) rfl
  obtain ⟨c,hc⟩ : ∃ c : Fin 3, a ≠ c := by
    exact (by decide : ∀ i : Fin 3, ∃ j, i ≠ j) a
  have hcu : G.Adj (p c) u := by
    by_contra k
    exact hc (same c a (fun h => k h.symm) hb).symm
  have hct : G.Adj (p c) t := by
    by_contra k
    exact hc (same a c ha (fun h => k h.symm))
  have cross := complementary_edge G odd p a c hc t u
    (fun g h => (cover g h).symm) hb ha htu
  rcases le_total (v c t) (v c u) with h | h
  · exact no (replace_seed G v hv p hp best a c hc u t hu ht hne cover hb hcu hct cross h)
  · exact no (replace_seed G v hv p hp best a c hc t u ht hu hne.symm
      (fun g h => (cover g h).symm) ha hct hcu cross h)

/-- On three agents the only additional obstruction to Hall's condition,
once all rows and columns are nonempty, is a pair forced to one position. -/
lemma hall_three (R : Fin 3 → Fin 3 → Prop) (has : ∀ i, ∃ x, R i x)
    (covered : ∀ x, ∃ i, R i x)
    (split : ∀ i j, i ≠ j → ∀ x, (∀ y, R i y → y = x) → (∀ y, R j y → y = x) → False) :
    ∃ p : Equiv.Perm (Fin 3), ∀ i, R i (p i) := by
  classical
  suffices h : ∃ f : Fin 3 → Fin 3, Function.Injective f ∧ ∀ i, R i (f i) by
    obtain ⟨f, hf, hp⟩ := h
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), hp⟩
  let T := fun i => Finset.univ.filter (R i)
  suffices h : ∀ S : Finset (Fin 3), S.card ≤ (S.biUnion T).card by
    obtain ⟨f, hf, ht⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective T).mp h
    exact ⟨f, hf, fun i => (Finset.mem_filter.mp (ht i)).2⟩
  intro S
  let U := S.biUnion T
  change S.card ≤ U.card
  by_cases hS : S = Finset.univ
  · have hU : U = Finset.univ := by
      ext x
      simp [U, T, hS, covered x]
    rw [hU, hS]
  have hlt := (Finset.card_lt_iff_ne_univ _).mpr hS
  rw [Fintype.card_fin] at hlt
  by_contra! h
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨x, hx⟩ := has i
  have mem (j : Fin 3) (hj : j ∈ S) (y : Fin 3) (hy : R j y) : y ∈ U :=
    Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
  have hpos := Finset.card_pos.mpr (show U.Nonempty from ⟨x, mem i hi x hx⟩)
  have forced (j : Fin 3) (hj : j ∈ S) (y : Fin 3) (hy : R j y) : y = x :=
    Finset.card_le_one.mp (by omega : U.card ≤ 1) y (mem j hj y hy) x (mem i hi x hx)
  obtain ⟨j,hj,k,hk,hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  exact split j k hne x (forced j hj) (forced k hk)

lemma permute_bundles {m : ℕ} {G : SimpleGraph (Fin m)} {v : Fin 3 → Fin m → ℝ}
    {A : Fin 3 → Finset (Fin m)} (hf : IsFeasible G A) (hm : IsMaximal G A)
    (p : Equiv.Perm (Fin 3)) (hp : ∀ i j, A j = ∅ ∨ ∃ g ∈ A j,
       (∑ t ∈ (A j).erase g, v i t) ≤ ∑ t ∈ A (p i), v i t) :
    ∃ B, IsFeasible G B ∧ IsMaximal G B ∧ IsEF1 v B := by
  refine ⟨A ∘ p, ⟨fun _ _ h => hf.1 _ _ (p.injective.ne h), fun i => hf.2 (p i)⟩,
    ?_, fun i j => hp i (p j)⟩
  intro u hu i
  apply hm u _ (p i)
  intro j
  obtain ⟨k,rfl⟩ := p.surjective j
  exact hu k

/-- When i accepts both alternatives and j accepts x, all positions are
covered. Failure of Hall forces the two agents other than i to x. -/
lemma force_pair (R : Fin 3 → Fin 3 → Prop) (has : ∀ i, ∃ x, R i x)
    (fail : ¬ ∃ p : Equiv.Perm (Fin 3), ∀ i, R i (p i))
    (i j x : Fin 3) (hij : i ≠ j)
    (hi : ∀ y, y ≠ x → R i y) (hj : R j x) :
    ∀ k, k ≠ i → ∀ y, R k y → y = x := by
  classical
  have covered (y) : ∃ k, R k y := by
    by_cases h : y = x
    · exact ⟨j,h.symm ▸ hj⟩
    exact ⟨i,hi y h⟩
  have hpair : ∃ a b, a ≠ b ∧ ∃ t, (∀ y, R a y → y = t) ∧ (∀ y, R b y → y = t) := by
    by_contra h
    exact fail (hall_three R has covered
      (fun a b hab t ha hb => h ⟨a,b,hab,t,ha,hb⟩))
  obtain ⟨a,b,hab,t,ha,hb⟩ := hpair
  obtain ⟨s,hs,ht⟩ := (by decide : ∀ x t : Fin 3, ∃ s : Fin 3, s ≠ x ∧ s ≠ t) x t
  have hia : i ≠ a := by
    intro h
    exact ht (ha s (h ▸ hi s hs))
  have hib : i ≠ b := by
    intro h
    exact ht (hb s (h ▸ hi s hs))
  have hw (k) (hk : k ≠ i) (y) (hy : R k y) : y = t := by
    rcases fin3_cover i a b hia hib hab k with e | rfl | rfl
    · exact (hk e).elim
    · exact ha y hy
    · exact hb y hy
  exact fun k hk y hy => (hw k hk y hy).trans (hw j hij.symm x hj).symm

/-- The pair forced by Hall must prefer every one-good deletion from the
marked bundle to each of the other two bundles. -/
lemma strict_demand {m : ℕ} (G : SimpleGraph (Fin m)) (v : Fin 3 → Fin m → ℝ)
    (hv : ∀ i g, 0 ≤ v i g)
    (no : ¬ ∃ A, IsFeasible G A ∧ IsMaximal G A ∧ IsEF1 v A)
    (R : Fin 3 → (Fin 3 → Finset (Fin m)) → Fin 3 → Prop)
    (hr : ∀ i A x, R i A x ↔ ∀ y, A y = ∅ ∨ ∃ g ∈ A y,
      (∑ t ∈ (A y).erase g, v i t) ≤ ∑ t ∈ A x, v i t)
    (A : Fin 3 → Finset (Fin m)) (hf : IsFeasible G A) (hm : IsMaximal G A)
    (i j x : Fin 3) (hij : i ≠ j)
    (hi : ∀ y, y ≠ x → R i A y) (hj : R j A x) :
    ∀ k, k ≠ i → ∀ y, y ≠ x → A x ≠ ∅ ∧
      ∀ g ∈ A x, (∑ t ∈ A y, v k t) < ∑ t ∈ (A x).erase g, v k t := by
  let T := fun k => R k A
  have has (k) : ∃ s, T k s := by
    obtain ⟨s,_,hs⟩ := Finset.exists_max_image Finset.univ
      (fun z => ∑ t ∈ A z, v k t) Finset.univ_nonempty
    exact ⟨s,(hr k A s).mpr fun z => weak_comparison (hv k) _ _ (hs z (Finset.mem_univ _))⟩
  have fail : ¬ ∃ p : Equiv.Perm (Fin 3), ∀ k, T k (p k) := by
    rintro ⟨p,hp⟩
    exact no (permute_bundles hf hm p (fun k => (hr k A (p k)).mp (hp k)))
  have forced := force_pair T has fail i j x hij hi hj
  intro k hk
  exact forced_position (v k) (hv k) A x
    (fun y h => forced k hk y ((hr k A y).mpr h))

/-- A maximum-value member of a closed family cannot have a successor
that contains a strictly preferable remainder. -/
lemma no_closed_family {m : ℕ} (w : Fin m → ℝ) (hw : ∀ g, 0 ≤ w g)
    (D : Finset (Fin m) → Finset (Fin m) → Prop)
    (hd : ∀ X Y, D X Y → X ≠ ∅ ∧ ∀ g ∈ X,
      (∑ a ∈ Y, w a) < ∑ a ∈ X.erase g, w a)
    (C : Finset (Finset (Fin m))) (hC : C.Nonempty)
    (next : ∀ Y ∈ C, ∃ X, D X Y ∧ ∃ g ∈ X, ∃ Z ∈ C, X.erase g ⊆ Z) : False := by
  obtain ⟨Y,hy,top⟩ := Finset.exists_max_image C (fun S => ∑ t ∈ S, w t) hC
  obtain ⟨X,h,g,hg,Z,hz,hsub⟩ := next Y hy
  have hs : (∑ a ∈ X.erase g, w a) ≤ ∑ a ∈ Z, w a :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hw t)
  exact ((hd X Y h).2 g hg).not_ge (hs.trans (top Z hz))

lemma demand_lower_bound {m : ℕ} (w : Fin m → ℝ) (hw : ∀ g, 0 ≤ w g)
    {X Y : Finset (Fin m)} (hd : X ≠ ∅ ∧ ∀ g ∈ X,
      (∑ a ∈ Y, w a) < ∑ a ∈ X.erase g, w a) : 2 ≤ X.card := by
  obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hd.1
  have h := lt_of_le_of_lt (Finset.sum_nonneg (s := Y) (f := w) (fun g _ => hw g)) (hd.2 x hx)
  have hne : X.erase x ≠ ∅ := fun e => by simp [e] at h
  have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  rw [Finset.card_erase_of_mem hx] at hpos
  omega

/-- Sum values first by bundle and then by good, counting appearances. -/
lemma sum_appearances {m n : ℕ} (w : Fin m → ℝ) (P : Fin n → Finset (Fin m)) :
    (∑ i, ∑ a ∈ P i, w a) =
    ∑ a, ((Finset.univ.filter (fun i => a ∈ P i)).card : ℝ) * w a := by
  classical
  calc
    (∑ i, ∑ a ∈ P i, w a) = ∑ i, ∑ a : Fin m, if a ∈ P i then w a else 0 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_filter]
      simp
    _ = ∑ a : Fin m, ∑ i, if a ∈ P i then w a else 0 := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

/-- The lower bundles collectively contain enough copies of each good
to rule out simultaneous strict preferences for the upper remainders. -/
lemma no_trade {m : ℕ} (w : Fin m → ℝ) (hw : ∀ g, 0 ≤ w g)
    (D : Finset (Fin m) → Finset (Fin m) → Prop)
    (hd : ∀ X Y, D X Y → X ≠ ∅ ∧ ∀ g ∈ X,
      (∑ a ∈ Y, w a) < ∑ a ∈ X.erase g, w a)
    (n : ℕ) (hn : 0 < n) (X Y : Fin n → Finset (Fin m)) (g : Fin n → Fin m)
    (hedge : ∀ j, D (X j) (Y j) ∧ g j ∈ X j)
    (cover : ∀ a, (Finset.univ.filter (fun j => a ∈ (X j).erase (g j))).card ≤
      (Finset.univ.filter (fun j => a ∈ Y j)).card) : False := by
  let R := fun j => (X j).erase (g j)
  have hlt : (∑ j, ∑ a ∈ Y j, w a) < ∑ j, ∑ a ∈ R j, w a := by
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨0,hn⟩,Finset.mem_univ _⟩ ?_
    intro j _
    exact (hd _ _ (hedge j).1).2 _ (hedge j).2
  rw [sum_appearances w Y, sum_appearances w R] at hlt
  apply hlt.not_ge
  refine Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right ?_ (hw a))
  exact_mod_cast cover a

/-- Moving a good into the cheaper alternative preserves both choices for p.
The profile q still accepts the shrunken bundle since it strictly preferred
each of its one-good deletions before the move. -/
lemma after_transfer {m : ℕ} (p q : Fin m → ℕ)
    (A B : Fin 3 → Finset (Fin m)) (x y : Fin 3)
    (hp : ∀ z, z ≠ x → ∀ d, A d = ∅ ∨ ∃ a ∈ A d,
      (∑ t ∈ (A d).erase a, p t) ≤ ∑ t ∈ A z, p t)
    (hq : ∀ z, z ≠ x → ∀ a ∈ A x, (∑ t ∈ A z, q t) < ∑ t ∈ (A x).erase a, q t)
    (hy : ∀ z, z ≠ x → (∑ t ∈ A y, p t) ≤ ∑ t ∈ A z, p t)
    (g : Fin m) (hg : g ∈ A x)
    (ex : B x = (A x).erase g) (ey : B y = insert g (A y))
    (ez : ∀ z, z ≠ x → z ≠ y → B z = A z) :
    (∀ z, z ≠ x → ∀ d, B d = ∅ ∨ ∃ a ∈ B d,
      (∑ t ∈ (B d).erase a, p t) ≤ ∑ t ∈ B z, p t) ∧
    (∀ d, B d = ∅ ∨ ∃ a ∈ B d, (∑ t ∈ (B d).erase a, q t) ≤ ∑ t ∈ B x, q t) := by
  have sub (z) (hz : z ≠ x) : A z ⊆ B z := by
    by_cases e : z = y
    · rw [e,ey]
      exact Finset.subset_insert _ _
    · rw [ez z hz e]
  constructor
  · intro z hz d
    have up : (∑ t ∈ A z, p t) ≤ ∑ t ∈ B z, p t := Finset.sum_le_sum_of_subset (sub z hz)
    by_cases e : d = y
    · rw [e,ey]
      refine .inr ⟨g,Finset.mem_insert_self _ _, le_trans ?_ ((hy z hz).trans up)⟩
      exact Finset.sum_le_sum_of_subset (by simp; exact Finset.erase_subset _ _)
    have subd : B d ⊆ A d := by
      by_cases f : d = x
      · rw [f,ex]
        exact Finset.erase_subset _ _
      rw [ez d f e]
    rcases (B d).eq_empty_or_nonempty with h | ⟨b,hb⟩
    · exact .inl h
    rcases hp z hz d with em | ⟨a,ha,le⟩
    · exact (Finset.nonempty_iff_ne_empty.mp ⟨b,subd hb⟩ em).elim
    right
    suffices h : ∃ u ∈ B d, (B d).erase u ⊆ (A d).erase a by
      obtain ⟨u,hu,hs⟩ := h
      exact ⟨u,hu,(Finset.sum_le_sum_of_subset hs).trans (le.trans up)⟩
    by_cases h : a ∈ B d
    · exact ⟨a,h,Finset.erase_subset_erase _ subd⟩
    refine ⟨b,hb,?_⟩
    intro t ht
    have k := Finset.mem_of_mem_erase ht
    exact Finset.mem_erase.mpr ⟨fun e => h (e ▸ k), subd k⟩
  · intro d
    by_cases h : d = x
    · rw [h]
      rcases (B x).eq_empty_or_nonempty with e | ⟨u,hu⟩
      · exact .inl e
      exact .inr ⟨u,hu,Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)⟩
    have bound : (∑ t ∈ A d, q t) ≤ ∑ t ∈ B x, q t := by
      rw [ex]
      exact (hq d h g hg).le
    by_cases e : d = y
    · rw [e] at bound
      rw [e,ey]
      exact .inr ⟨g,Finset.mem_insert_self _ _, (Finset.sum_le_sum_of_subset
        (by simp; exact Finset.erase_subset _ _ : (insert g (A y)).erase g ⊆ A y)).trans bound⟩
    rw [ez d h e]
    rcases (A d).eq_empty_or_nonempty with em | ⟨b,hb⟩
    · exact .inl em
    exact .inr ⟨b,hb,(Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)).trans bound⟩

theorem main : H1 → H2 → OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2_H2_R1.H2 := by
  classical
  intro hpair hmany m hm G w hw _ _ hind _ _ _ _ hbal _ odd hcol
  let v := fun i g => (w i g : ℝ)
  have hv (i g) : 0 ≤ v i g := Nat.cast_nonneg _
  by_cases h5 : m = 5
  · exact five_nonbip h5 G v hv odd
  have h6 : 6 ≤ m := by omega
  by_contra no
  have hblocks : ¬ ∃ P : Finset (Finset (Fin m)),
      (∀ S ∈ P, S.card ≤ 3 ∨ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧
      (∀ S ∈ P, ∀ T ∈ P, S ≠ T → ∀ u ∈ S, ∀ v ∈ T, u ≠ v ∧ ¬ G.Adj u v) ∧
      ∀ u, (∀ S ∈ P, u ∉ S) → ∃ S ∈ P, 3 ≤ S.card ∧ ∀ v ∈ S, G.Adj u v := by
    rintro ⟨P,hs,hsep,hb⟩
    exact no (from_blocks G w hw P hs hsep hb)
  let R := fun (i : Fin 3) (A : Fin 3 → Finset (Fin m)) (x : Fin 3) =>
    ∀ y, A y = ∅ ∨ ∃ g ∈ A y, (∑ t ∈ (A y).erase g, v i t) ≤ ∑ t ∈ A x, v i t
  have force := strict_demand G v hv no R (fun _ _ _ => Iff.rfl)
  let ix := fun b : Bool => if b then (1 : Fin 3) else 0
  have diff (b) : ix b ≠ ix (!b) := by cases b <;> decide
  have third (b) : (2 : Fin 3) ≠ ix b := by cases b <;> decide
  let W := fun b => w (ix b)
  let T := fun b => R (ix b)
  have hT (b A x) : T b A x ↔ ∀ y, A y = ∅ ∨ ∃ g ∈ A y,
      (∑ a ∈ (A y).erase g, W b a) ≤ ∑ a ∈ A x, W b a := by
    simp only [T,R,v,W,← Nat.cast_sum,Nat.cast_le]
  have bal (b) : ∃ A, IsFeasible G A ∧ IsMaximal G A ∧ ∀ x, T b A x := hbal (ix b)
  have uniq (b A x) (hf : IsFeasible G A) (hm' : IsMaximal G A)
      (h : ∀ y, y ≠ x → T b A y) (hx : T (!b) A x) (y) (hy : T (!b) A y) : y = x := by
    by_contra hne
    have bad := force A hf hm' (ix b) (ix (!b)) x (diff b) h hx
      (ix (!b)) (diff b).symm y hne
    rcases hy x with em | ⟨g,hg,hle⟩
    · exact bad.1 em
    exact (bad.2 g hg).not_ge hle
  let D := fun X Y => ∃ (b : Bool) (A : Fin 3 → Finset (Fin m)) (x y : Fin 3),
      IsFeasible G A ∧ IsMaximal G A ∧ y ≠ x ∧ (∀ z, z ≠ x → T b A z) ∧
      T (!b) A x ∧ A x = X ∧ A y = Y
  have hd (X Y) (h : D X Y) : X ≠ ∅ ∧ ∀ g ∈ X,
      (∑ a ∈ Y, v 2 a) < ∑ a ∈ X.erase g, v 2 a := by
    obtain ⟨b,A,x,y,hf,hm',hne,hi,hj,rfl,rfl⟩ := h
    exact force A hf hm' (ix b) (ix (!b)) x (diff b) hi hj 2 (third b) y hne
  by_cases hsmall : ∃ X Y, D X Y ∧ X.card = 2
  · obtain ⟨C,hC,step⟩ := hpair m h6 G odd hcol hind hblocks W (fun b => hw (ix b))
      T hT bal uniq D (fun _ _ => Iff.rfl) hsmall
    exact no_closed_family (v 2) (hv 2) D hd C hC step
  have large (X Y) (h : D X Y) : 3 ≤ X.card := by
    have h2 := demand_lower_bound (v 2) (hv 2) (hd X Y h)
    have hne : X.card ≠ 2 := fun e => hsmall ⟨X,Y,h,e⟩
    omega
  have stuck : ∃ (A : Fin 3 → Finset (Fin m)) (x y : Fin 3),
      IsFeasible G A ∧ IsMaximal G A ∧ 3 ≤ (A x).card ∧ y ≠ x ∧
      ∀ g ∈ A x, ¬ ∃ B, IsFeasible G B ∧ IsMaximal G B ∧
        B x = (A x).erase g ∧ B y = insert g (A y) ∧
        ∀ z, z ≠ x → z ≠ y → B z = A z := by
    let marks := fun (A : Fin 3 → Finset (Fin m)) (x : Fin 3) =>
      IsFeasible G A ∧ IsMaximal G A ∧ (∀ z, z ≠ x → T false A z) ∧ T true A x
    let sizes := Finset.univ.filter (fun S : Finset (Fin m) => ∃ A x, marks A x ∧ A x = S)
    have nonempty : sizes.Nonempty := by
      obtain ⟨A,hf,hm',ha⟩ := bal false
      obtain ⟨x,_,top⟩ := Finset.exists_max_image Finset.univ
        (fun z => ∑ t ∈ A z, v (ix true) t) Finset.univ_nonempty
      have best : T true A x := fun d =>
        weak_comparison (hv (ix true)) _ _ (top d (Finset.mem_univ _))
      exact ⟨A x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        A,x,⟨hf,hm',fun z _ => ha z,best⟩,rfl⟩⟩
    obtain ⟨S,hS,least⟩ := Finset.exists_min_image sizes Finset.card nonempty
    obtain ⟨A,x,⟨hf,hm',hp,hq⟩,rfl⟩ := (Finset.mem_filter.mp hS).2
    have rest_nonempty : (Finset.univ.erase x).Nonempty := by
      obtain ⟨t,ht⟩ := (by decide : ∀ s : Fin 3, ∃ t : Fin 3, t ≠ s) x
      exact ⟨t, Finset.mem_erase.mpr ⟨ht,Finset.mem_univ _⟩⟩
    obtain ⟨y,hy,low⟩ := Finset.exists_min_image (Finset.univ.erase x)
      (fun z => ∑ t ∈ A z, W false t) rest_nonempty
    have hyx := (Finset.mem_erase.mp hy).1
    have hd' : D (A x) (A y) := ⟨false,A,x,y,hf,hm',hyx,hp,hq,rfl,rfl⟩
    refine ⟨A,x,y,hf,hm',large _ _ hd',hyx,?_⟩
    rintro g hg ⟨B,hbf,hbm,ex,ey,ez⟩
    have bound (z) (hz : z ≠ x) (a) (ha : a ∈ A x) :
        (∑ t ∈ A z, W true t) < ∑ t ∈ (A x).erase a, W true t := by
      have h := (force A hf hm' (ix false) (ix true) x (diff false) hp hq (ix true)
        (diff false).symm z hz).2 a ha
      simp only [v, ← Nat.cast_sum, Nat.cast_lt] at h
      exact h
    obtain ⟨hp',hq'⟩ := after_transfer (W false) (W true) A B x y
      (fun z hz => (hT _ _ _).mp (hp z hz)) bound
      (fun z hz => low z (Finset.mem_erase.mpr ⟨hz,Finset.mem_univ _⟩)) g hg ex ey ez
    have mark : marks B x := ⟨hbf,hbm,fun z hz => (hT _ _ _).mpr (hp' z hz),
      (hT _ _ _).mpr hq'⟩
    have le := least (B x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, B,x,mark,rfl⟩)
    rw [ex] at le
    exact (Finset.card_erase_lt_of_mem hg).not_ge le
  obtain ⟨n,hn,X,Y,g,hg,hcover⟩ := hmany m h6 G odd hcol hind hblocks W
    (fun b => hw (ix b)) T hT bal uniq D (fun _ _ => Iff.rfl) large stuck
  exact no_trade (v 2) (hv 2) D hd n hn X Y g hg hcover

end OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2_H2_R1_H2_R1
