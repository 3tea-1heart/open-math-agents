import OMAReductions.R_Erdos743_erdos_743_R3

-- Reduction Erdos743.erdos_743.R3.H1.R1 of step Erdos743.erdos_743.R3.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos743_erdos_743_R3_H1_R1

/-!
Fractional edge choices and the repair of isolated conflicts.

Set aside the tree of order two. The other trees together use at most
n.choose 2 - 1 edges, even if the images overlap. A free edge therefore
finishes any packing of the remaining trees. This handles n at most three.

For each larger tree, fix a set of host edges and allow a choice of one
extra edge. One way to obtain choices is to fix a copy with a leaf
removed, and vary where the missing leaf goes. The fixed sets must be
disjoint and avoid every option. We allow fractional weight of at least
one per tree, with capacity TWO per optional edge.

Double counting gives Hall on two copies of each option. Rounding yields
actual injective tree placements. Each tree can now share only one edge
and only with one other tree. The two slots give distinct Boolean labels
to the two trees in each conflict.

Minimize the number of trees involved in conflicts. If any such tree
can be placed anew clear of all the others, updating it alone strictly
shrinks the set of affected trees. The second question only concerns
the blocked case and only asks to shrink that set, allowing other
conflicts to persist.
-/

open SimpleGraph Erdos743
open scoped Classical

private lemma count_indices (n : ℕ) (hn : 2 ≤ n) :
    (∑ i : Set.Icc 3 n, (i.val - 1)) + 1 = n.choose 2 := by
  have count : ∀ m : ℕ, (∑ j ∈ Finset.range m, (j+2)) + 1 = (m+2).choose 2 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [Finset.sum_range_succ, show m.succ+2 = (m+2)+1 by omega,
        Nat.choose_succ_succ, Nat.choose_one_right, show Nat.succ 1 = 2 by rfl]
      omega
  have eq : (∑ i : Set.Icc 3 n, (i.val - 1)) =
      ∑ j ∈ Finset.range (n-2), (j+2) := by
    refine Finset.sum_bij (fun i _ => i.val - 3) ?_ ?_ ?_ ?_
    · intro i _
      have := i.property
      simp only [Set.mem_Icc] at this
      exact Finset.mem_range.mpr (by omega)
    · intro i _ j _ e
      have hi := i.property
      have hj := j.property
      simp only [Set.mem_Icc] at hi hj
      apply Subtype.ext
      omega
    · intro j hj
      have := Finset.mem_range.mp hj
      exact ⟨⟨j+3, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Finset.mem_univ _, by simp⟩
    · intro i _
      have := i.property
      simp only [Set.mem_Icc] at this
      omega
  rw [eq, count, Nat.sub_add_cancel hn]

private lemma spare {n : ℕ} (hn : 2 ≤ n) (T : (k : ℕ) → SimpleGraph (Fin k))
    (tr : ∀ k ∈ Set.Icc 3 n, (T k).IsTree)
    (f : (i : Set.Icc 3 n) → Fin i → Fin n) (hi : ∀ i, Function.Injective (f i)) :
    ∃ x y : Fin n, x ≠ y ∧ ∀ i : Set.Icc 3 n, s(x,y) ∉ ((T i).map (f i)).edgeSet := by
  let F := fun i : Set.Icc 3 n => ((T i).map (f i)).edgeFinset
  let U := Finset.univ.biUnion F
  have size : U.card ≤ ∑ i : Set.Icc 3 n, (i.val - 1) := by
    apply le_trans Finset.card_biUnion_le
    apply Finset.sum_le_sum
    intro i _
    let g : Fin i ↪ Fin n := ⟨f i, hi i⟩
    change ((T i).map g).edgeFinset.card ≤ i.val - 1
    have he : ((T i).map g).edgeFinset.card = (T i).edgeFinset.card := by
      convert SimpleGraph.card_edgeFinset_map g (T i) using 2
      first | rfl | (ext e; simp only [mem_edgeFinset])
    rw [he]
    have := (tr i i.property).card_edgeFinset
    rw [Fintype.card_fin] at this
    omega
  have notAll : ¬ (⊤ : SimpleGraph (Fin n)).edgeFinset ⊆ U := by
    intro all
    have le := Finset.card_le_card all
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at le
    have := count_indices n hn
    omega
  obtain ⟨e, he, hU⟩ := Finset.not_subset.mp notAll
  induction e using Sym2.inductionOn with
  | _ x y =>
    refine ⟨x, y, (SimpleGraph.mem_edgeSet _ |>.mp (mem_edgeFinset.mp he)).ne, ?_⟩
    intro i h
    exact hU (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, mem_edgeFinset.mpr h⟩)

private lemma finish_two {n : ℕ} (hn : 2 ≤ n) (T : (k : ℕ) → SimpleGraph (Fin k))
    (tr : ∀ k ∈ Set.Icc 3 n, (T k).IsTree)
    (pack : IsPacking n (Set.Icc 3 n) T) : IsPacking n (Set.Icc 2 n) T := by
  obtain ⟨f, hi, hd⟩ := pack
  obtain ⟨x, y, hxy, free⟩ := spare hn T tr f hi
  let g : (i : Set.Icc 2 n) → Fin i → Fin n :=
    fun i => if h : 3 ≤ i.val then f ⟨i.val, h, i.property.2⟩
      else fun v => if v.val = 0 then x else y
  refine ⟨g, ?_, ?_⟩
  · intro i
    have b := i.property.1
    dsimp only [g]
    split
    · exact hi _
    · intro u v e
      apply Fin.ext
      dsimp only at e
      split_ifs at e <;> first | contradiction | omega
  · intro i j lt
    have li := i.property.1
    have lj : 3 ≤ j.val := by omega
    dsimp only [g]
    rw [dif_pos lj]
    by_cases h : 3 ≤ i.val
    · rw [dif_pos h]
      exact hd _ _ lt
    rw [dif_neg h]
    apply Set.disjoint_left.mpr
    intro e he hj
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨hne, a, b, _, ha, hb⟩ := (map_adj' _ _ _ _).mp ((mem_edgeSet _).mp he)
      subst u
      subst v
      split_ifs at hne hj <;> first
        | contradiction
        | exact free _ hj
        | rw [Sym2.eq_swap] at hj; exact free _ hj

private lemma tiny {n : ℕ} (u : n ≤ 3) (T : (k : ℕ) → SimpleGraph (Fin k)) :
    IsPacking n (Set.Icc 3 n) T := by
  refine ⟨fun i => Fin.castLE i.property.2, fun i => ?_, ?_⟩
  · intro a b e
    exact Fin.ext (congrArg (fun x : Fin n => x.val) e)
  · intro i j lt
    have := i.property.1
    have := j.property.2
    omega

private lemma two_slots {I E : Type} [Fintype I] [DecidableEq E]
    (A : I → Finset E) (w : I → E → ℚ)
    (pos : ∀ i e, 0 ≤ w i e)
    (row : ∀ i, 1 ≤ ∑ e ∈ A i, w i e)
    (col : ∀ e, ∑ i, w i e ≤ 2) :
    ∃ d : I → E, ∃ c : I → Bool, (∀ i, d i ∈ A i) ∧
      ∀ i j, i ≠ j → d i = d j → c i ≠ c j := by
  let L := fun i => A i ×ˢ (Finset.univ : Finset Bool)
  have hall : ∀ S : Finset I, S.card ≤ (S.biUnion L).card := by
    intro S
    let U := S.biUnion A
    have hu : (S.card : ℚ) ≤ U.card * 2 := by
      calc
        (S.card : ℚ) = ∑ _i ∈ S, (1 : ℚ) := by simp
        _ ≤ ∑ i ∈ S, ∑ e ∈ A i, w i e := Finset.sum_le_sum fun i _ => row i
        _ ≤ ∑ i ∈ S, ∑ e ∈ U, w i e := by
          apply Finset.sum_le_sum
          intro i hi
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun e he => Finset.mem_biUnion.mpr ⟨i, hi, he⟩) (fun e _ _ => pos i e)
        _ = ∑ e ∈ U, ∑ i ∈ S, w i e := Finset.sum_comm
        _ ≤ ∑ _e ∈ U, (2 : ℚ) := by
          refine Finset.sum_le_sum fun e _ => le_trans ?_ (col e)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => pos i e)
        _ = U.card * 2 := by simp
    have eq : S.biUnion L = U ×ˢ (Finset.univ : Finset Bool) := by
      ext x
      simp [U, L]
    rw [eq, Finset.card_product, Finset.card_univ, Fintype.card_bool]
    exact_mod_cast hu
  obtain ⟨f, inj, mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective L).mp hall
  refine ⟨fun i => (f i).1, fun i => (f i).2, fun i => (Finset.mem_product.mp (mem i)).1,
    fun i j ne e b => ne (inj (Prod.ext e b))⟩

private lemma start_sparse (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (core :
    ∃ C : Set.Icc 3 n → Set (Sym2 (Fin n)),
    ∃ A : Set.Icc 3 n → Finset (Sym2 (Fin n)),
    ∃ w : Set.Icc 3 n → Sym2 (Fin n) → ℚ,
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
      (∀ i, ∀ e ∈ A i, ∀ j, e ∉ C j) ∧
      (∀ i, ∀ e ∈ A i, ∃ f : Fin i.val → Fin n, Function.Injective f ∧
        ((T i.val).map f).edgeSet ⊆ insert e (C i)) ∧
      (∀ i e, 0 ≤ w i e) ∧
      (∀ i, 1 ≤ ∑ e ∈ A i, w i e) ∧
      (∀ e, ∑ i, w i e ≤ 2)) :
    let edges := fun (f : (i : Set.Icc 3 n) → Fin i → Fin n) (i : Set.Icc 3 n) =>
      ((T i).map (f i)).edgeSet
    let sparse := fun (f : (i : Set.Icc 3 n) → Fin i → Fin n) => (∀ i, Function.Injective (f i)) ∧
      ∃ d : Set.Icc 3 n → Sym2 (Fin n), ∃ c : Set.Icc 3 n → Bool,
        ∀ i j, i ≠ j → ∀ e ∈ edges f i, e ∈ edges f j →
          e = d i ∧ e = d j ∧ c i ≠ c j
    ∃ f, sparse f := by
  obtain ⟨C, A, w, disj, away, fits, pos, row, col⟩ := core
  obtain ⟨d, c, mem, slots⟩ := two_slots A w pos row col
  choose f inj sub using fun i => fits i (d i) (mem i)
  refine ⟨f, inj, d, c, ?_⟩
  intro i j ne e hi hj
  rcases Set.mem_insert_iff.mp (sub i hi) with a | a <;>
    rcases Set.mem_insert_iff.mp (sub j hj) with b | b
  · exact ⟨a, b, slots i j ne (a.symm.trans b)⟩
  · exact (away i _ (mem i) j (a ▸ b)).elim
  · exact (away j _ (mem j) i (b ▸ a)).elim
  · exact (Set.disjoint_left.mp (disj i j ne) a b).elim

private lemma clear_one (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)) :
    let edges := fun (f : (i : Set.Icc 3 n) → Fin i → Fin n) (i : Set.Icc 3 n) =>
      ((T i).map (f i)).edgeSet
    let sparse := fun (f : (i : Set.Icc 3 n) → Fin i → Fin n) => (∀ i, Function.Injective (f i)) ∧
      ∃ d : Set.Icc 3 n → Sym2 (Fin n), ∃ c : Set.Icc 3 n → Bool,
        ∀ i j, i ≠ j → ∀ e ∈ edges f i, e ∈ edges f j →
          e = d i ∧ e = d j ∧ c i ≠ c j
    let bad := fun f => {i | ∃ j, i ≠ j ∧ ¬ Disjoint (edges f i) (edges f j)}
    let blocked := fun f => ∀ i ∈ bad f, ∀ a : Fin i.val → Fin n,
      Function.Injective a → ∃ j, i ≠ j ∧ ¬ Disjoint ((T i.val).map a).edgeSet (edges f j)
    ∀ f, sparse f → ¬ blocked f → ∃ g, sparse g ∧ bad g ⊂ bad f := by
  intro edges sparse bad blocked f hf h
  obtain ⟨inj, d, c, pair⟩ := hf
  unfold blocked at h
  push Not at h
  obtain ⟨i, hi, a, ha, free⟩ := h
  let g := Function.update f i a
  have move : g i = a := Function.update_self _ _ _
  have stay : ∀ j, j ≠ i → g j = f j :=
    fun j ne => Function.update_of_ne ne _ _
  have isolated (j) (ne : i ≠ j) : Disjoint (edges g i) (edges g j) := by
    dsimp only [edges]
    rw [move, stay j ne.symm]
    exact free j ne
  have unchanged (j) (ne : j ≠ i) : edges g j = edges f j := by
    dsimp only [edges]
    rw [stay j ne]
  have clean : i ∉ bad g := by
    rintro ⟨j, ne, clash⟩
    exact clash (isolated j ne)
  refine ⟨g, ⟨?_, d, c, ?_⟩, ?_, fun sub => clean (sub hi)⟩
  · intro j
    by_cases e : j = i
    · subst j
      rw [move]
      exact ha
    · rw [stay j e]
      exact inj j
  · intro j k ne e hj hk
    by_cases hj' : j = i
    · subst j
      exact (Set.disjoint_left.mp (isolated k ne) hj hk).elim
    by_cases hk' : k = i
    · subst k
      exact (Set.disjoint_left.mp (isolated j ne.symm) hk hj).elim
    rw [unchanged j hj'] at hj
    rw [unchanged k hk'] at hk
    exact pair j k ne e hj hk
  · rintro j ⟨k, ne, clash⟩
    by_cases hj : j = i
    · subst j
      exact (clash (isolated k ne)).elim
    by_cases hk : k = i
    · subst k
      exact (clash (isolated j ne.symm).symm).elim
    rw [unchanged j hj, unchanged k hk] at clash
    exact ⟨k, ne, clash⟩

/-- Disjoint fixed edge sets with fractional options for one more edge per tree.
The budget on an optional edge is two. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 3 n, (T k).IsTree) →
    (∀ k ∈ Set.Icc 3 n, ∀ v : Fin k, ((T k).neighborSet v).ncard ≤ Nat.sqrt n) →
    ∃ C : Set.Icc 3 n → Set (Sym2 (Fin n)),
    ∃ A : Set.Icc 3 n → Finset (Sym2 (Fin n)),
    ∃ w : Set.Icc 3 n → Sym2 (Fin n) → ℚ,
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
      (∀ i, ∀ e ∈ A i, ∀ j, e ∉ C j) ∧
      (∀ i, ∀ e ∈ A i, ∃ f : Fin i.val → Fin n, Function.Injective f ∧
        ((T i.val).map f).edgeSet ⊆ insert e (C i)) ∧
      (∀ i e, 0 ≤ w i e) ∧
      (∀ i, 1 ≤ ∑ e ∈ A i, w i e) ∧
      (∀ e, ∑ i, w i e ≤ 2)

/-- Repair a placement with isolated pairs of overlapping trees, in the case
where none of those trees can be placed clear of all the others on its own. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 3 n, (T k).IsTree) →
    (∀ k ∈ Set.Icc 3 n, ∀ v : Fin k, ((T k).neighborSet v).ncard ≤ Nat.sqrt n) →
    let edges := fun (f : (i : Set.Icc 3 n) → Fin i → Fin n) (i : Set.Icc 3 n) =>
      ((T i).map (f i)).edgeSet
    let sparse := fun (f : (i : Set.Icc 3 n) → Fin i → Fin n) => (∀ i, Function.Injective (f i)) ∧
      ∃ d : Set.Icc 3 n → Sym2 (Fin n), ∃ c : Set.Icc 3 n → Bool,
        ∀ i j, i ≠ j → ∀ e ∈ edges f i, e ∈ edges f j →
          e = d i ∧ e = d j ∧ c i ≠ c j
    let bad := fun f => {i | ∃ j, i ≠ j ∧ ¬ Disjoint (edges f i) (edges f j)}
    let blocked := fun f => ∀ i ∈ bad f, ∀ a : Fin i.val → Fin n,
      Function.Injective a → ∃ j, i ≠ j ∧ ¬ Disjoint ((T i.val).map a).edgeSet (edges f j)
    ∀ f, sparse f → (bad f).Nonempty → blocked f →
      ∃ g, sparse g ∧ bad g ⊂ bad f

theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_R3.H1 := by
  intro options repair n hn T tr deg
  have incl : Set.Icc 3 n ⊆ Set.Icc 2 n := fun _ h => ⟨le_trans (by decide : 2 ≤ 3) h.1, h.2⟩
  have trees : ∀ k ∈ Set.Icc 3 n, (T k).IsTree := fun k h => tr k (incl h)
  apply finish_two hn T trees
  rcases le_or_gt n 3 with small | large
  · exact tiny small T
  have bd : ∀ k ∈ Set.Icc 3 n, ∀ v : Fin k, ((T k).neighborSet v).ncard ≤ Nat.sqrt n :=
    fun k h => deg k (incl h)
  let edges := fun (f : (i : Set.Icc 3 n) → Fin i → Fin n) (i : Set.Icc 3 n) =>
    ((T i).map (f i)).edgeSet
  let sparse := fun (f : (i : Set.Icc 3 n) → Fin i → Fin n) => (∀ i, Function.Injective (f i)) ∧
    ∃ d : Set.Icc 3 n → Sym2 (Fin n), ∃ c : Set.Icc 3 n → Bool,
      ∀ i j, i ≠ j → ∀ e ∈ edges f i, e ∈ edges f j →
        e = d i ∧ e = d j ∧ c i ≠ c j
  let bad := fun f => {i | ∃ j, i ≠ j ∧ ¬ Disjoint (edges f i) (edges f j)}
  let blocked := fun f => ∀ i ∈ bad f, ∀ a : Fin i.val → Fin n,
    Function.Injective a → ∃ j, i ≠ j ∧ ¬ Disjoint ((T i.val).map a).edgeSet (edges f j)
  obtain ⟨f₀, h₀⟩ := start_sparse n T (options n large T trees bd)
  have ex : ∃ m : ℕ, ∃ f, sparse f ∧ (bad f).ncard = m := ⟨_, f₀, h₀, rfl⟩
  obtain ⟨f, hf, eq⟩ := Nat.find_spec ex
  refine ⟨f, hf.1, ?_⟩
  intro i j lt
  by_contra clash
  have dirty : (bad f).Nonempty :=
    ⟨i, j, fun e => (ne_of_lt lt) (congrArg Subtype.val e), clash⟩
  have improve : ∃ g, sparse g ∧ bad g ⊂ bad f := by
    by_cases stuck : blocked f
    · exact repair n large T trees bd f hf dirty stuck
    · exact clear_one n T f hf stuck
  obtain ⟨g, hg, smaller⟩ := improve
  have lb : Nat.find ex ≤ (bad g).ncard := Nat.find_min' ex ⟨g, hg, rfl⟩
  exact (Set.ncard_lt_ncard smaller).not_ge (eq.le.trans lb)

end OMA.R_Erdos743_erdos_743_R3_H1_R1
