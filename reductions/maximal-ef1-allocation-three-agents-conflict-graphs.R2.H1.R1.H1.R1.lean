import OMAReductions.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2_H1_R1

-- Reduction maximal-ef1-allocation-three-agents-conflict-graphs.R2.H1.R1.H1.R1
-- Credit: @minimumnz
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/376541
-- Uses the greedy_partition_three_ef1 and ef1_iff_nat lemmas of @justinehler.
-- The parent problem is Section 6 of Dividing Conflicting Items Fairly, arXiv:2506.14149.

/-!
Two restrictions on a possible counterexample.
First, in every independent set S of at least three vertices, some
outside vertex must be able to join a subset of weight at least one third
of the weight left after two deletions. Otherwise a greedy partition of S
is already maximal and EF1.

Second, choose a feasible EF1 allocation with largest total assigned weight.
An unassigned good compatible with any bundle must conflict with every
minimum bundle. In every compatible bundle, each deletion leaving at most
the minimum gives a two-sided bound on the incoming weight. The lower
bound follows from insertion and the upper bound from replacement.
The remaining cases distinguish whether two still assignable goods conflict.
-/

namespace OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2_H1_R1_H1_R1

open Finset
open scoped Classical
open OMA.S_maximal_ef1_allocation_three_agents_conflict_graphs
open OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2_H1_R1
  (greedy_partition_three_ef1 ef1_iff_nat)

variable {m : ℕ} {G : SimpleGraph (Fin m)} {w : Fin m → ℕ}

private lemma leftover {A : Fin 3 → Finset (Fin m)} (h : ¬ IsMaximal G A) :
    ∃ x, (∀ i, x ∉ A i) ∧ ∃ j, ∀ y ∈ A j, ¬ G.Adj x y := by
  unfold IsMaximal at h
  push Not at h
  exact h

private lemma density
    (hn : ¬ ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
      IsEF1 (fun _ g => (w g : ℝ)) A)
    (S : Finset (Fin m)) (hS : 3 ≤ S.card) (hi : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    ∃ x ∉ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
      (∑ y ∈ S, w y) ≤ 3 * (∑ y ∈ S.filter (fun y => ¬ G.Adj x y), w y) + w a + w b := by
  classical
  obtain ⟨A, hd, he, hs, hc, hf⟩ := greedy_partition_three_ef1 w (S.card - 3) S (by omega)
  have hfe : IsFeasible G A := ⟨hd, fun i u hu v hv => hi u (hs i hu) v (hs i hv)⟩
  obtain ⟨x, hx, j, hj⟩ := leftover (G := G) (A := A)
    (fun h => hn ⟨A, hfe, h, hf⟩)
  have hxs : x ∉ S := by
    intro h
    obtain ⟨i, hi'⟩ := hc x h
    exact hx i hi'
  have hpart : univ.biUnion A = S := by
    ext y
    simp only [mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨i, hy⟩ => hs i hy, hc y⟩
  have hd' : ((univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint A :=
    fun i _ j _ hij => hd i j hij
  have htot := sum_biUnion (s := univ) (t := A) (f := w) hd'
  rw [hpart, Fin.sum_univ_three] at htot
  have hsub : A j ⊆ S.filter (fun y => ¬ G.Adj x y) :=
    fun y hy => mem_filter.mpr ⟨hs j hy, hj y hy⟩
  have hle := sum_le_sum_of_subset (f := w) hsub
  have hbound (i : Fin 3) : ∃ a ∈ A i, (∑ y ∈ A i, w y) ≤ (∑ y ∈ A j, w y) + w a := by
    rcases (ef1_iff_nat w A).mp hf j i with h | ⟨a, ha, h⟩
    · exact ((he i).ne_empty h).elim
    · exact ⟨a, ha, by have := add_sum_erase (A i) w ha; omega⟩
  have two (i k : Fin 3) (hik : i ≠ k)
      (ht : (∑ y ∈ S, w y) = (∑ y ∈ A j, w y) + (∑ y ∈ A i, w y) + ∑ y ∈ A k, w y) :
      ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
        (∑ y ∈ S, w y) ≤ 3 * (∑ y ∈ S.filter (fun y => ¬ G.Adj x y), w y) + w a + w b := by
    obtain ⟨a, ha, ha'⟩ := hbound i
    obtain ⟨b, hb, hb'⟩ := hbound k
    exact ⟨a, hs i ha, b, hs k hb, fun h => disjoint_left.mp (hd i k hik) ha (h.symm ▸ hb),
      by omega⟩
  refine ⟨x, hxs, ?_⟩
  fin_cases j
  · exact two 1 2 (by decide) (by simpa using htot)
  · exact two 0 2 (by decide) (htot.trans (congrArg (fun z => z + (∑ y ∈ A 2, w y)) (Nat.add_comm _ _)))
  · exact two 0 1 (by decide) (by simpa [add_comm, add_assoc, add_left_comm] using htot)

private lemma optimal {m : ℕ} (G : SimpleGraph (Fin m)) (w : Fin m → ℕ) :
    ∃ A, IsFeasible G A ∧ IsEF1 (fun _ g => (w g : ℝ)) A ∧
      ∀ B, IsFeasible G B → IsEF1 (fun _ g => (w g : ℝ)) B →
        (∑ i, ∑ y ∈ B i, w y) ≤ ∑ i, ∑ y ∈ A i, w y := by
  classical
  let F := univ.filter fun B => IsFeasible G B ∧ IsEF1 (fun _ g => (w g : ℝ)) B
  have hF : F.Nonempty := by
    refine ⟨fun _ => ∅, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    simp [IsFeasible, IsEF1]
  obtain ⟨A, ha, h⟩ := exists_max_image F (fun B => ∑ i, ∑ y ∈ B i, w y) hF
  obtain ⟨hf, he⟩ := (mem_filter.mp ha).2
  exact ⟨A, hf, he, fun B hb he' => h B (mem_filter.mpr ⟨mem_univ _, hb, he'⟩)⟩

private lemma replace_bound {A : Fin 3 → Finset (Fin m)}
    (hf : IsFeasible G A) (he : IsEF1 (fun _ g => (w g : ℝ)) A)
    (ho : ∀ B, IsFeasible G B → IsEF1 (fun _ g => (w g : ℝ)) B →
      (∑ i, ∑ y ∈ B i, w y) ≤ ∑ i, ∑ y ∈ A i, w y)
    (l : Fin 3) (hl : ∀ i, (∑ y ∈ A l, w y) ≤ ∑ y ∈ A i, w y)
    (x : Fin m) (hx : ∀ i, x ∉ A i) (j : Fin 3) (hj : ∀ y ∈ A j, ¬ G.Adj x y)
    (T : Finset (Fin m)) (ht : T ⊆ A j)
    (hs : ∃ g ∈ insert x T, (∑ y ∈ (insert x T).erase g, w y) ≤ ∑ y ∈ A l, w y) :
    w x + (∑ y ∈ T, w y) ≤ ∑ y ∈ A j, w y := by
  classical
  by_contra! h
  let B : Fin 3 → Finset (Fin m) := fun i => if i = j then insert x T else A i
  have hBj : B j = insert x T := if_pos rfl
  have hBi (i) (hi : i ≠ j) : B i = A i := if_neg hi
  have hdis (k) (hk : k ≠ j) : Disjoint (insert x T) (A k) := by
    apply disjoint_left.mpr
    intro y hy hyk
    rcases mem_insert.mp hy with rfl | hyt
    · exact hx k hyk
    · exact disjoint_left.mp (hf.1 j k hk.symm) (ht hyt) hyk
  have hfe : IsFeasible G B := by
    constructor
    · intro i k hik
      by_cases hi : i = j
      · subst i
        rw [hBj, hBi k hik.symm]
        exact hdis k hik.symm
      by_cases hk : k = j
      · subst k
        rw [hBj, hBi i hi]
        exact (hdis i hi).symm
      rw [hBi i hi, hBi k hk]
      exact hf.1 i k hik
    · intro i y hy z hz
      by_cases hi : i = j
      · subst i
        rw [hBj] at hy hz
        rcases mem_insert.mp hy with rfl | hyt <;> rcases mem_insert.mp hz with rfl | hzt
        · exact G.loopless.irrefl _
        · exact hj _ (ht hzt)
        · exact fun h => hj _ (ht hyt) h.symm
        · exact hf.2 j _ (ht hyt) _ (ht hzt)
      rw [hBi i hi] at hy hz
      exact hf.2 i y hy z hz
  have hlt : (∑ y ∈ A j, w y) < ∑ y ∈ B j, w y := by
    rw [hBj, sum_insert (fun h => hx j (ht h))]
    exact h
  have hle (i) : (∑ y ∈ A i, w y) ≤ ∑ y ∈ B i, w y := by
    by_cases hi : i = j
    · subst i; exact hlt.le
    rw [hBi i hi]
  have hef : IsEF1 (fun _ g => (w g : ℝ)) B := by
    apply (ef1_iff_nat w B).mpr
    intro i k
    by_cases hk : k = j
    · subst k
      rw [hBj]
      obtain ⟨g, hg, hle'⟩ := hs
      exact Or.inr ⟨g, hg, hle'.trans ((hl i).trans (hle i))⟩
    rw [hBi k hk]
    rcases (ef1_iff_nat w A).mp he i k with h0 | ⟨g, hg, hg'⟩
    · exact Or.inl h0
    · exact Or.inr ⟨g, hg, hg'.trans (hle i)⟩
  exact (not_lt_of_ge (ho B hfe hef))
    (sum_lt_sum (fun i _ => hle i) ⟨j, mem_univ _, hlt⟩)

def H1 : Prop :=
  ∀ (m : ℕ), 5 ≤ m → ∀ (G : SimpleGraph (Fin m)) (w : Fin m → ℕ),
    (∀ g, 0 < w g) →
    G.Connected →
    (∀ v, ∃ u, u ≠ v ∧ ¬ G.Adj v u) →
    (∃ v, ∃ S : Finset (Fin m), 3 ≤ S.card ∧ ∀ u ∈ S, G.Adj v u) →
    (∃ I : Finset (Fin m), 3 ≤ I.card ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
    (¬ ∃ I : Finset (Fin m), 3 ≤ I.card ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
      ∀ u ∉ I, ∀ v ∈ I, G.Adj u v) →
    (¬ ∃ U : Finset (Fin m), ∀ P : Fin 3 → Finset (Fin m),
      (∀ i, P i ⊆ U ∧ (P i).card ≤ 1) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
        ∀ i, P i ⊆ A i ∧ A i ⊆ U ∧ (A i).card ≤ 2) →
    (¬ ∃ B : Fin 3 → Fin 3 → Finset (Fin m), ∀ r : Fin 3,
      IsFeasible G (B r) ∧ IsMaximal G (B r) ∧
      (∀ j, ∃ g ∈ B j j, (B j j).erase g ⊆ B r j ∧ (j ≠ r → g ∉ B r j)) ∧
      ∀ (_ j k : Fin 3), j ≠ r →
        B r j = ∅ ∨ ∃ g ∈ B r j,
          (∑ h ∈ (B r j).erase g, (w h : ℝ)) ≤ ∑ h ∈ B r k, (w h : ℝ)) →
    (∃ c : Fin m → Bool, ∀ u v, G.Adj u v → c u ≠ c v) →
    (∀ S : Finset (Fin m), 3 ≤ S.card → (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) →
      ∃ x ∉ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
        (∑ y ∈ S, w y) ≤ 3 * (∑ y ∈ S.filter (fun y => ¬ G.Adj x y), w y) + w a + w b) →
    ∀ A, IsFeasible G A → IsEF1 (fun _ g => (w g : ℝ)) A →
    (∀ B, IsFeasible G B → IsEF1 (fun _ g => (w g : ℝ)) B →
      (∑ i, ∑ y ∈ B i, w y) ≤ ∑ i, ∑ y ∈ A i, w y) →
    let U := univ.filter fun x => (∀ i, x ∉ A i) ∧ ∃ j, ∀ y ∈ A j, ¬ G.Adj x y
    U.Nonempty →
    ∀ l : Fin 3, (∀ i, (∑ y ∈ A l, w y) ≤ ∑ y ∈ A i, w y) →
    (∀ x ∈ U, ∃ y ∈ A l, G.Adj x y) →
    (∀ x ∈ U, ∀ j, (∀ y ∈ A j, ¬ G.Adj x y) →
      (∑ y ∈ A l, w y) < (∑ y ∈ A j, w y) ∧
      ∀ g ∈ A j, (∑ y ∈ A l, w y) < w x + (∑ y ∈ (A j).erase g, w y) ∧
        ((∑ y ∈ (A j).erase g, w y) ≤ (∑ y ∈ A l, w y) → w x ≤ w g)) →
    (∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y) →
    ∃ B, IsFeasible G B ∧ IsMaximal G B ∧ IsEF1 (fun _ g => (w g : ℝ)) B

def H2 : Prop :=
  ∀ (m : ℕ), 5 ≤ m → ∀ (G : SimpleGraph (Fin m)) (w : Fin m → ℕ),
    (∀ g, 0 < w g) →
    G.Connected →
    (∀ v, ∃ u, u ≠ v ∧ ¬ G.Adj v u) →
    (∃ v, ∃ S : Finset (Fin m), 3 ≤ S.card ∧ ∀ u ∈ S, G.Adj v u) →
    (∃ I : Finset (Fin m), 3 ≤ I.card ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
    (¬ ∃ I : Finset (Fin m), 3 ≤ I.card ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
      ∀ u ∉ I, ∀ v ∈ I, G.Adj u v) →
    (¬ ∃ U : Finset (Fin m), ∀ P : Fin 3 → Finset (Fin m),
      (∀ i, P i ⊆ U ∧ (P i).card ≤ 1) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
        ∀ i, P i ⊆ A i ∧ A i ⊆ U ∧ (A i).card ≤ 2) →
    (¬ ∃ B : Fin 3 → Fin 3 → Finset (Fin m), ∀ r : Fin 3,
      IsFeasible G (B r) ∧ IsMaximal G (B r) ∧
      (∀ j, ∃ g ∈ B j j, (B j j).erase g ⊆ B r j ∧ (j ≠ r → g ∉ B r j)) ∧
      ∀ (_ j k : Fin 3), j ≠ r →
        B r j = ∅ ∨ ∃ g ∈ B r j,
          (∑ h ∈ (B r j).erase g, (w h : ℝ)) ≤ ∑ h ∈ B r k, (w h : ℝ)) →
    (∃ c : Fin m → Bool, ∀ u v, G.Adj u v → c u ≠ c v) →
    (∀ S : Finset (Fin m), 3 ≤ S.card → (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) →
      ∃ x ∉ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
        (∑ y ∈ S, w y) ≤ 3 * (∑ y ∈ S.filter (fun y => ¬ G.Adj x y), w y) + w a + w b) →
    ∀ A, IsFeasible G A → IsEF1 (fun _ g => (w g : ℝ)) A →
    (∀ B, IsFeasible G B → IsEF1 (fun _ g => (w g : ℝ)) B →
      (∑ i, ∑ y ∈ B i, w y) ≤ ∑ i, ∑ y ∈ A i, w y) →
    let U := univ.filter fun x => (∀ i, x ∉ A i) ∧ ∃ j, ∀ y ∈ A j, ¬ G.Adj x y
    U.Nonempty →
    ∀ l : Fin 3, (∀ i, (∑ y ∈ A l, w y) ≤ ∑ y ∈ A i, w y) →
    (∀ x ∈ U, ∃ y ∈ A l, G.Adj x y) →
    (∀ x ∈ U, ∀ j, (∀ y ∈ A j, ¬ G.Adj x y) →
      (∑ y ∈ A l, w y) < (∑ y ∈ A j, w y) ∧
      ∀ g ∈ A j, (∑ y ∈ A l, w y) < w x + (∑ y ∈ (A j).erase g, w y) ∧
        ((∑ y ∈ (A j).erase g, w y) ≤ (∑ y ∈ A l, w y) → w x ≤ w g)) →
    (∃ x ∈ U, ∃ y ∈ U, G.Adj x y) →
    ∃ B, IsFeasible G B ∧ IsMaximal G B ∧ IsEF1 (fun _ g => (w g : ℝ)) B

theorem main : H1 → H2 → OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2_H1_R1.H1 := by
  intro h₁ h₂ m hm G w hw hco hnu hd hi hni hU hB hbi
  by_contra hn
  have hmS := density hn
  obtain ⟨A, hf, he, ho⟩ := optimal G w
  obtain ⟨l, _, hl⟩ := exists_min_image univ (fun i => ∑ y ∈ A i, w y) univ_nonempty
  have hmin (i) : (∑ y ∈ A l, w y) ≤ ∑ y ∈ A i, w y := hl i (mem_univ i)
  let U := univ.filter fun x => (∀ i, x ∉ A i) ∧ ∃ j, ∀ y ∈ A j, ¬ G.Adj x y
  have hue : U.Nonempty := by
    obtain ⟨x, hx⟩ := leftover (G := G) (A := A) (fun h => hn ⟨A, hf, h, he⟩)
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  have block : ∀ x ∈ U, ∀ j, (∀ y ∈ A j, ¬ G.Adj x y) →
      (∑ y ∈ A l, w y) < (∑ y ∈ A j, w y) ∧
      ∀ g ∈ A j, (∑ y ∈ A l, w y) < w x + (∑ y ∈ (A j).erase g, w y) ∧
        ((∑ y ∈ (A j).erase g, w y) ≤ (∑ y ∈ A l, w y) → w x ≤ w g) := by
    intro x hx j hj
    have hxA := (mem_filter.mp hx).2.1
    have hb := replace_bound hf he ho l hmin x hxA j hj
    have himp : ¬ ∃ g ∈ insert x (A j),
        (∑ y ∈ (insert x (A j)).erase g, w y) ≤ ∑ y ∈ A l, w y := by
      intro h
      have := hb (A j) (Subset.refl _) h
      have := hw x
      omega
    constructor
    · by_contra! h
      exact himp ⟨x, mem_insert_self _ _, by simpa [hxA j] using h⟩
    intro g hg
    have hxg : x ≠ g := fun h => hxA j (h.symm ▸ hg)
    have hxT : x ∉ (A j).erase g := fun h => hxA j (mem_of_mem_erase h)
    constructor
    · by_contra! h
      refine himp ⟨g, mem_insert_of_mem hg, ?_⟩
      rw [erase_insert_of_ne hxg, sum_insert hxT]
      exact h
    intro h
    have hswap := hb ((A j).erase g) (erase_subset _ _) ⟨x, mem_insert_self _ _,
      by simpa [hxT] using h⟩
    have := add_sum_erase (A j) w hg
    omega
  have covered : ∀ x ∈ U, ∃ y ∈ A l, G.Adj x y := by
    intro x hx
    by_contra! h
    exact (lt_irrefl _ (block x hx l h).1)
  apply hn
  by_cases hedge : ∃ x ∈ U, ∃ y ∈ U, G.Adj x y
  · exact h₂ m hm G w hw hco hnu hd hi hni hU hB hbi hmS A hf he ho hue l hmin covered block hedge
  · push Not at hedge
    exact h₁ m hm G w hw hco hnu hd hi hni hU hB hbi hmS A hf he ho hue l hmin covered block hedge

end OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2_H1_R1_H1_R1
