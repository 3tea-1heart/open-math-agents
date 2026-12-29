import OMAReductions.R_arxiv_2208_08809_R2

/-!
# Reducing the split-edge search to vertex sets or finite assignments

For a fixed split, a row can miss at most one solid edge at either endpoint.
After the set of endpoints has been fixed, filling in missing eligible rows
therefore cannot decrease the deficit. Supermodularity now shows that it
suffices to test the induced rows on the 2^n vertex sets.

The second certificate avoids any universal quantifier over subsets.
Give the rows levels. At each level supply a packing for the prefix through
that level, leaving at most one more unfilled place than the deficit of
one chosen set of strictly earlier rows. The packing can vary with the
level. This is the primal and dual bound for an ordinary bipartite matching
with copies of each row. For nonnegative weights this second certificate
is equivalent to the deficit criterion, by certificate_iff.

The remaining construction problems are separated by parity of the order.
The split-degree parities must sum to zero modulo two. Complementing the
two shores of a cut changes this parity exactly for graphs of odd order.
-/
-- Credit: @PythonProgrammer77
-- Source: @MattGaiser's deficit formulation in arxiv-2208.08809.R2.

namespace OMA.R_arxiv_2208_08809_R2_H2_R1

open Finset
open scoped Classical

section Deficit
variable {I J : Type} [DecidableEq J]

lemma uncross [DecidableEq I] (w : I → ℤ) (N : I → Finset J) (A B : Finset I) :
    let D := fun T : Finset I => (∑ i ∈ T, w i) - (T.biUnion N).card
    D A + D B ≤ D (A ∪ B) + D (A ∩ B) := by
  have h : (A ∩ B).biUnion N ⊆ A.biUnion N ∩ B.biUnion N := by
    exact subset_inter
      (biUnion_subset_biUnion_of_subset_left N inter_subset_left)
      (biUnion_subset_biUnion_of_subset_left N inter_subset_right)
  have h1 := card_le_card h
  have h2 := card_union_add_card_inter (A.biUnion N) (B.biUnion N)
  have h3 := sum_union_inter (s₁ := A) (s₂ := B) (f := w)
  dsimp only
  rw [union_biUnion]
  omega

/-- An assignment of distinct signs bounds the deficit on every subfamily. -/
lemma pack_upper (w : I → ℤ) (N : I → Finset J) (P : Finset I) (f : I → Finset J)
    (hf : ∀ e ∈ P, f e ⊆ N e ∧ ((f e).card : ℤ) ≤ w e)
    (hd : (P : Set I).PairwiseDisjoint f) {A : Finset I} (hA : A ⊆ P) :
    (∑ e ∈ A, w e) - ((A.biUnion N).card : ℤ) ≤
      ∑ e ∈ P, (w e - ((f e).card : ℤ)) := by
  have h : A.biUnion f ⊆ A.biUnion N := by
    intro j hj
    obtain ⟨e,he,hj⟩ := mem_biUnion.mp hj
    exact mem_biUnion.mpr ⟨e,he,(hf e (hA he)).1 hj⟩
  have hd' : (A : Set I).PairwiseDisjoint f := fun _ hi _ hj hne => hd (hA hi) (hA hj) hne
  have hc := card_le_card h
  rw [card_biUnion hd'] at hc
  calc
    _ ≤ ∑ e ∈ A, (w e - ((f e).card : ℤ)) := by
      rw [sum_sub_distrib]
      exact sub_le_sub_left (by exact_mod_cast hc) _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hA fun e he _ =>
      sub_nonneg.mpr (hf e he).2

lemma from_packing [DecidableEq I] (R : Finset I) (w : I → ℤ) (N : I → Finset J) :
    let D := fun T : Finset I => (∑ i ∈ T, w i) - (T.biUnion N).card
    (∃ level : I → ℕ, (∀ e ∈ R, level e < R.card) ∧ ∀ e ∈ R,
      let P := R.filter fun u => level u ≤ level e
      ∃ L ⊆ R.filter (fun u => level u < level e), ∃ f : I → Finset J,
        (∀ u ∈ P, f u ⊆ N u ∧ ((f u).card : ℤ) ≤ w u) ∧
        (P : Set I).PairwiseDisjoint f ∧
        (∑ u ∈ P, (w u - ((f u).card : ℤ))) ≤ D L + 1) →
    ∀ A ⊆ R, A.Nonempty → ∃ T ⊂ A, D A ≤ D T + 1 := by
  intro D cert A hA hn
  obtain ⟨level,_,h⟩ := cert
  obtain ⟨e,he,hm⟩ := A.exists_max_image level hn
  let P := R.filter fun u => level u ≤ level e
  obtain ⟨L,hL,f,hf,hd,hb⟩ := h e (hA he)
  have hsub : A ∪ L ⊆ P := by
    refine union_subset ?_ ?_
    · exact fun i hi => mem_filter.mpr ⟨hA hi,hm i hi⟩
    · intro i hi
      obtain ⟨hi',hl⟩ := mem_filter.mp (hL hi)
      exact mem_filter.mpr ⟨hi',hl.le⟩
  have hu : D (A ∪ L) ≤ D L + 1 := (pack_upper w N P f hf hd hsub).trans hb
  have hdif : D A + D L ≤ D (A ∪ L) + D (A ∩ L) := uncross w N A L
  refine ⟨A ∩ L,(ssubset_iff_of_subset inter_subset_left).mpr ⟨e,he,?_⟩,by omega⟩
  intro hel
  exact (lt_irrefl _) (mem_filter.mp (hL (mem_inter.mp hel).2)).2

/-- When every missing row adds at most two columns relative to A,
the deficit is monotone between A and B. -/
lemma fill_rows [DecidableEq I] (w : I → ℤ) (N : I → Finset J) {A B : Finset I}
    (hAB : A ⊆ B)
    (hcost : ∀ i ∈ B, 2 ≤ w i)
    (hN : ∀ i ∈ B, ∃ x y, N i ⊆ insert x (insert y (A.biUnion N))) :
    (∑ i ∈ A, w i) - ((A.biUnion N).card : ℤ) ≤
      (∑ i ∈ B, w i) - ((B.biUnion N).card : ℤ) := by
  suffices h : ∀ C : Finset I, C ⊆ B →
      (∑ i ∈ A, w i) - ((A.biUnion N).card : ℤ) ≤
      (∑ i ∈ C ∪ A, w i) - (((C ∪ A).biUnion N).card : ℤ) by
    simpa only [union_eq_left.mpr hAB] using h B (Subset.refl _)
  intro C
  induction C using Finset.induction_on with
  | empty => simp
  | @insert e C he ih =>
    intro hC
    obtain ⟨h₁,h₂⟩ := insert_subset_iff.mp hC
    rw [insert_union]
    by_cases hm : e ∈ C ∪ A
    · rw [insert_eq_of_mem hm]
      exact ih h₂
    obtain ⟨x,y,hxy⟩ := hN e h₁
    have hg : A.biUnion N ⊆ (C ∪ A).biUnion N :=
      biUnion_subset_biUnion_of_subset_left N subset_union_right
    have hs : N e ∪ (C ∪ A).biUnion N ⊆ insert x (insert y ((C ∪ A).biUnion N)) :=
      union_subset (hxy.trans (insert_subset_insert x (insert_subset_insert y hg)))
        (fun _ hx => mem_insert_of_mem (mem_insert_of_mem hx))
    have hc := card_le_card hs
    have h₃ := card_insert_le x (insert y ((C ∪ A).biUnion N))
    have h₄ := card_insert_le y ((C ∪ A).biUnion N)
    have hw := hcost e h₁
    apply (ih h₂).trans
    rw [sum_insert hm, biUnion_insert]
    omega

end Deficit

section Vertices

variable {V J : Type} [DecidableEq V] [DecidableEq J]

lemma from_vertices (R : Finset (V × V)) (w : V × V → ℤ)
    (N : V × V → Finset J) (W : V → Finset J)
    (hw : ∀ e ∈ R, 2 ≤ w e)
    (hub : ∀ e ∈ R, N e ⊆ W e.1 ∪ W e.2)
    (miss : ∀ e ∈ R, ∃ f, W e.1 ∪ W e.2 ⊆ insert f (N e)) :
    let D := fun T : Finset (V × V) => (∑ i ∈ T, w i) - (T.biUnion N).card
    let C := fun X : Finset V => R.filter (fun e => e.1 ∈ X ∧ e.2 ∈ X)
    (∀ X : Finset V, X.Nonempty → ∃ Y ⊂ X, D (C X) ≤ D (C Y) + 1) →
    ∀ A ⊆ R, A.Nonempty → ∃ T ⊂ A, D A ≤ D T + 1 := by
  intro D C test A hA hne
  let X := A.biUnion fun e => ({e.1,e.2} : Finset V)
  have ends (e) (he : e ∈ A) : e.1 ∈ X ∧ e.2 ∈ X :=
    ⟨mem_biUnion.mpr ⟨e,he,by simp⟩,mem_biUnion.mpr ⟨e,he,by simp⟩⟩
  have hX : X.Nonempty := by
    obtain ⟨e,he⟩ := hne
    exact ⟨_,(ends e he).1⟩
  obtain ⟨Y,hY,hy⟩ := test X hX
  have hs : A ∪ C Y ⊆ C X := by
    refine union_subset (fun i hi => mem_filter.mpr ⟨hA hi, ends i hi⟩) ?_
    intro i hi
    obtain ⟨hr,h₁,h₂⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hr,hY.1 h₁,hY.1 h₂⟩
  have seen (v : V) (hv : v ∈ X) : ∃ f, W v ⊆ insert f ((A ∪ C Y).biUnion N) := by
    obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv
    obtain ⟨f,hf⟩ := miss e (hA he)
    have k : N e ⊆ (A ∪ C Y).biUnion N :=
      fun _ hx => mem_biUnion.mpr ⟨e,mem_union_left _ he,hx⟩
    refine ⟨f,Subset.trans ?_ (hf.trans (insert_subset_insert f k))⟩
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact subset_union_left
    · exact subset_union_right
  have hf : D (A ∪ C Y) ≤ D (C X) := by
    refine fill_rows w N hs (fun e he => hw _ (mem_filter.mp he).1) ?_
    intro e he
    obtain ⟨hr,h₁,h₂⟩ := mem_filter.mp he
    obtain ⟨x,hx⟩ := seen _ h₁
    obtain ⟨y,hy'⟩ := seen _ h₂
    refine ⟨x,y,(hub e hr).trans (union_subset ?_ ?_)⟩
    · exact hx.trans (insert_subset_insert x (fun _ h => mem_insert_of_mem h))
    · exact hy'.trans (fun _ h => mem_insert_of_mem h)
  have hu : D A + D (C Y) ≤ D (A ∪ C Y) + D (A ∩ C Y) := uncross w N A (C Y)
  refine ⟨A ∩ C Y,⟨inter_subset_left,?_⟩,by omega⟩
  intro he
  apply hY.2
  intro v hv
  obtain ⟨e,hem,he'⟩ := mem_biUnion.mp hv
  have ep := (mem_filter.mp (mem_inter.mp (he hem)).2).2
  simp only [mem_insert,mem_singleton] at he'
  rcases he' with rfl|rfl
  · exact ep.1
  · exact ep.2

end Vertices

section Converse

variable {I J : Type} [DecidableEq I] [DecidableEq J]

/-- Add the common pool of b dummy signs. Each row i has w i copies.
Hall's theorem fills all the copies, using at most b dummies altogether. -/
lemma packing_exists (P : Finset I) (w : I → ℤ) (N : I → Finset J)
    (hw : ∀ i ∈ P, 0 ≤ w i) (b : ℤ)
    (h : ∀ A ⊆ P, (∑ i ∈ A, w i) - ((A.biUnion N).card : ℤ) ≤ b) :
    ∃ f : I → Finset J,
      (∀ i ∈ P, f i ⊆ N i ∧ ((f i).card : ℤ) ≤ w i) ∧
      (P : Set I).PairwiseDisjoint f ∧
      (∑ i ∈ P, (w i - ((f i).card : ℤ))) ≤ b := by
  have hb : 0 ≤ b := by simpa using h ∅ (empty_subset _)
  let E := (i : P) × Fin (w i.val).toNat
  let pool := range b.toNat
  let M : E → Finset (J ⊕ ℕ) := fun i => (N i.1.val).disjSum pool
  have hall : ∀ S : Finset E, S.card ≤ (S.biUnion M).card := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl|hne
    · simp
    let A := S.image fun i => i.1.val
    have hA : A ⊆ P := by
      intro i hi
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      exact x.1.property
    have hc : S.card ≤ (A.sigma fun i => range (w i).toNat).card := by
      refine card_le_card_of_injOn (fun x : E => ⟨x.1.val,x.2.val⟩) ?_ ?_
      · intro x hx
        exact mem_sigma.mpr ⟨mem_image_of_mem _ hx,mem_range.mpr x.2.isLt⟩
      · rintro ⟨⟨i,hi⟩,j⟩ _ ⟨⟨k,hk⟩,l⟩ _ eq
        simp only [Sigma.mk.injEq] at eq
        obtain ⟨rfl,ht⟩ := eq
        have : j = l := Fin.ext (eq_of_heq ht)
        subst l
        rfl
    simp only [card_sigma,card_range] at hc
    have he : (∑ i ∈ A, w i) = ((∑ i ∈ A, (w i).toNat : ℕ) : ℤ) := by
      push_cast
      exact sum_congr rfl fun i hi => (Int.toNat_of_nonneg (hw i (hA hi))).symm
    have hs : (A.biUnion N).disjSum pool ⊆ S.biUnion M := by
      intro j hj
      cases j with
      | inl j =>
        obtain ⟨i,hi,hj⟩ := mem_biUnion.mp (inl_mem_disjSum.mp hj)
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
        exact mem_biUnion.mpr ⟨x,hx,inl_mem_disjSum.mpr hj⟩
      | inr j =>
        obtain ⟨x,hx⟩ := hne
        exact mem_biUnion.mpr ⟨x,hx,inr_mem_disjSum.mpr (inr_mem_disjSum.mp hj)⟩
    apply le_trans _ (card_le_card hs)
    rw [card_disjSum,show pool.card = b.toNat from card_range _]
    have := h A hA
    omega
  obtain ⟨g,hg,gm⟩ := (all_card_le_biUnion_card_iff_exists_injective M).mp hall
  let U : I → Finset (J ⊕ ℕ) := fun i =>
    if hi : i ∈ P then univ.image (fun j : Fin (w i).toNat => g ⟨⟨i,hi⟩,j⟩) else ∅
  have hU (i) (hi : i ∈ P) : U i ⊆ (N i).disjSum pool := by
    unfold U
    rw [dif_pos hi]
    intro j hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    exact gm ⟨⟨i,hi⟩,k⟩
  have hu (i) (hi : i ∈ P) : (U i).card = (w i).toNat := by
    unfold U
    rw [dif_pos hi, card_image_of_injective,card_univ,Fintype.card_fin]
    intro j k e
    have h' := hg e
    exact Fin.ext (congrArg (fun x : E => x.2.val) h')
  have hdis : (P : Set I).PairwiseDisjoint U := by
    intro i hi j hj hne
    apply disjoint_left.mpr
    intro z h₁ h₂
    unfold U at h₁ h₂
    rw [dif_pos (show i ∈ P from hi)] at h₁
    rw [dif_pos (show j ∈ P from hj)] at h₂
    obtain ⟨k,_,hk⟩ := mem_image.mp h₁
    obtain ⟨l,_,hl⟩ := mem_image.mp h₂
    exact hne (congrArg (fun x : E => x.1.val) (hg (hk.trans hl.symm)))
  refine ⟨fun i => (U i).toLeft,?_,?_,?_⟩
  · intro i hi
    refine ⟨(subset_disjSum.mp (hU i hi)).1,?_⟩
    have hcard : (U i).toLeft.card ≤ (w i).toNat := card_toLeft_le.trans (hu i hi).le
    exact (Int.ofNat_le.mpr hcard).trans_eq (Int.toNat_of_nonneg (hw i hi))
  · intro i hi j hj hne
    exact disjoint_left.mpr fun _ hz hz' =>
      disjoint_left.mp (hdis hi hj hne) (mem_toLeft.mp hz) (mem_toLeft.mp hz')
  · have hd : (P : Set I).PairwiseDisjoint (fun i => (U i).toRight) := by
      intro i hi j hj hne
      exact disjoint_left.mpr fun _ hz hz' =>
        disjoint_left.mp (hdis hi hj hne) (mem_toRight.mp hz) (mem_toRight.mp hz')
    have hs : (P.biUnion fun i => (U i).toRight) ⊆ pool :=
      biUnion_subset.mpr fun i hi => (subset_disjSum.mp (hU i hi)).2
    have ht := card_le_card hs
    rw [card_biUnion hd,show pool.card = b.toNat from card_range _] at ht
    calc
      _ = ((∑ i ∈ P, (U i).toRight.card : ℕ) : ℤ) := by
        push_cast
        refine sum_congr rfl fun i hi => ?_
        have hsum : (U i).toLeft.card + (U i).toRight.card = (U i).card := card_toLeft_add_card_toRight
        have := hu i hi
        have := hw i hi
        omega
      _ ≤ b := by omega

/-- Use a proper subset maximizing the deficit as the preceding prefix.
Repeat inside that subset. A single level can contain several new rows. -/
lemma make_levels (w : I → ℤ) (N : I → Finset J) (R : Finset I) :
    let D := fun T : Finset I => (∑ i ∈ T, w i) - (T.biUnion N).card
    (∀ A ⊆ R, A.Nonempty → ∃ T ⊂ A, D A ≤ D T + 1) →
    ∃ l : I → ℕ, (∀ e ∈ R, l e < R.card) ∧
      ∀ e ∈ R, ∃ L ⊆ R.filter (fun u => l u < l e),
        ∀ A ⊆ R.filter (fun u => l u ≤ l e), D A ≤ D L + 1 := by
  intro D
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    intro h
    rcases R.eq_empty_or_nonempty with rfl | hn
    · exact ⟨fun _ => 0,by simp⟩
    obtain ⟨W,hW,hw⟩ := h R (Subset.refl _) hn
    let K := R.powerset.filter (fun T => T ⊂ R)
    have mem (T) (ht : T ⊂ R) : T ∈ K := mem_filter.mpr ⟨mem_powerset.mpr ht.1,ht⟩
    obtain ⟨L,hL0,hmax⟩ := K.exists_max_image D ⟨W,mem W hW⟩
    have hL : L ⊂ R := (mem_filter.mp hL0).2
    have lt := card_lt_card hL
    obtain ⟨l,hl,good⟩ := ih L hL (fun A hA => h A (hA.trans hL.1))
    let r := fun i => if i ∈ L then l i else L.card
    refine ⟨r,?_,?_⟩
    · intro i _
      dsimp only [r]
      split
      · exact (hl i ‹_›).trans lt
      · exact lt
    intro e he
    by_cases heL : e ∈ L
    · obtain ⟨B,hB,hb⟩ := good e heL
      refine ⟨B,?_,?_⟩
      · intro i hi
        obtain ⟨hi',hli⟩ := mem_filter.mp (hB hi)
        exact mem_filter.mpr ⟨hL.1 hi',by simpa only [r,if_pos hi',if_pos heL] using hli⟩
      · intro A hA
        apply hb
        intro i hi
        have hle := (mem_filter.mp (hA hi)).2
        dsimp only [r] at hle
        rw [if_pos heL] at hle
        by_cases hi' : i ∈ L
        · exact mem_filter.mpr ⟨hi',by simpa only [if_pos hi'] using hle⟩
        · rw [if_neg hi'] at hle
          exact False.elim ((hl e heL).not_ge hle)
    · refine ⟨L,?_,?_⟩
      · intro i hi
        exact mem_filter.mpr ⟨hL.1 hi,by simpa only [r,if_pos hi,if_neg heL] using hl i hi⟩
      · intro A hA
        have hAR : A ⊆ R := hA.trans (filter_subset _ _)
        by_cases hr : R ⊆ A
        · rw [Subset.antisymm hAR hr]
          exact hw.trans (add_le_add_left (hmax W (mem W hW)) _)
        · have := hmax A (mem A ⟨hAR,hr⟩)
          omega


/-- The level certificate is both necessary and sufficient. All levels can
be bounded by the number of rows and the assignments can be checked by
cardinality and disjointness alone. -/
lemma certificate_iff (R : Finset I) (w : I → ℤ) (N : I → Finset J)
    (hw : ∀ i ∈ R, 0 ≤ w i) :
    let D := fun T : Finset I => (∑ i ∈ T, w i) - (T.biUnion N).card
    (∃ level : I → ℕ, (∀ e ∈ R, level e < R.card) ∧ ∀ e ∈ R,
      let P := R.filter fun u => level u ≤ level e
      ∃ L ⊆ R.filter (fun u => level u < level e), ∃ f : I → Finset J,
        (∀ u ∈ P, f u ⊆ N u ∧ ((f u).card : ℤ) ≤ w u) ∧
        (P : Set I).PairwiseDisjoint f ∧
        (∑ u ∈ P, (w u - ((f u).card : ℤ))) ≤ D L + 1) ↔
    ∀ A ⊆ R, A.Nonempty → ∃ T ⊂ A, D A ≤ D T + 1 := by
  intro D
  refine ⟨from_packing R w N,?_⟩
  intro h
  obtain ⟨l,hb,hl⟩ := make_levels w N R h
  refine ⟨l,hb,?_⟩
  intro e he P
  obtain ⟨L,hL,hmax⟩ := hl e he
  exact ⟨L,hL,packing_exists P w N (fun i hi => hw i (mem_filter.mp hi).1) (D L + 1) hmax⟩

end Converse

/-- Construct a certified split for graphs of odd order. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Odd n → G.Connected →
    ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) →
    ∃ M : Finset (Sym2 (Fin n)),
      let A := fun v => (univ.filter fun w => G.Adj v w).image (fun w => s(v,w))
      let W := fun v => A v \ M
      let P := fun v => (A v ∩ M).card % 2
      let R : Finset (Fin n × Fin n) := univ.filter fun (u,v) =>
        u < v ∧ G.Adj u v ∧ P u = P v
      let cost := fun (e : Fin n × Fin n) =>
        if s(e.1,e.2) ∈ M ∧ (A e.1).card ≠ (A e.2).card then 3 else (2 : ℤ)
      let cols := fun (e : Fin n × Fin n) =>
        (W e.1 ∪ W e.2).filter fun f => f ≠ s(e.1,e.2) ∨ (A e.1).card ≠ (A e.2).card
      let δ := fun S : Finset (Fin n × Fin n) =>
        (∑ e ∈ S, cost e) - (S.biUnion cols).card
      let C := fun X : Finset (Fin n) => R.filter fun e => e.1 ∈ X ∧ e.2 ∈ X
      (∀ X : Finset (Fin n), X.Nonempty → ∃ Y ⊂ X, δ (C X) ≤ δ (C Y) + 1) ∨
      (∃ level : Fin n × Fin n → ℕ, (∀ e ∈ R, level e < R.card) ∧ ∀ e ∈ R,
        let P := R.filter fun u => level u ≤ level e
        ∃ L ⊆ R.filter (fun u => level u < level e), ∃ f : Fin n × Fin n → Finset (Sym2 (Fin n)),
          (∀ u ∈ P, f u ⊆ cols u ∧ ((f u).card : ℤ) ≤ cost u) ∧
          (P : Set (Fin n × Fin n)).PairwiseDisjoint f ∧
          (∑ u ∈ P, (cost u - ((f u).card : ℤ))) ≤ δ L + 1)

/-- Construct a certified split for graphs of even order. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Even n → G.Connected →
    ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) →
    ∃ M : Finset (Sym2 (Fin n)),
      let A := fun v => (univ.filter fun w => G.Adj v w).image (fun w => s(v,w))
      let W := fun v => A v \ M
      let P := fun v => (A v ∩ M).card % 2
      let R : Finset (Fin n × Fin n) := univ.filter fun (u,v) =>
        u < v ∧ G.Adj u v ∧ P u = P v
      let cost := fun (e : Fin n × Fin n) =>
        if s(e.1,e.2) ∈ M ∧ (A e.1).card ≠ (A e.2).card then 3 else (2 : ℤ)
      let cols := fun (e : Fin n × Fin n) =>
        (W e.1 ∪ W e.2).filter fun f => f ≠ s(e.1,e.2) ∨ (A e.1).card ≠ (A e.2).card
      let δ := fun S : Finset (Fin n × Fin n) =>
        (∑ e ∈ S, cost e) - (S.biUnion cols).card
      let C := fun X : Finset (Fin n) => R.filter fun e => e.1 ∈ X ∧ e.2 ∈ X
      (∀ X : Finset (Fin n), X.Nonempty → ∃ Y ⊂ X, δ (C X) ≤ δ (C Y) + 1) ∨
      (∃ level : Fin n × Fin n → ℕ, (∀ e ∈ R, level e < R.card) ∧ ∀ e ∈ R,
        let P := R.filter fun u => level u ≤ level e
        ∃ L ⊆ R.filter (fun u => level u < level e), ∃ f : Fin n × Fin n → Finset (Sym2 (Fin n)),
          (∀ u ∈ P, f u ⊆ cols u ∧ ((f u).card : ℤ) ≤ cost u) ∧
          (P : Set (Fin n × Fin n)).PairwiseDisjoint f ∧
          (∑ u ∈ P, (cost u - ((f u).card : ℤ))) ≤ δ L + 1)

theorem main : H1 → H2 → OMA.R_arxiv_2208_08809_R2.H2 := by
  intro h1 h2 n G hg hk
  have cert :
    ∃ M : Finset (Sym2 (Fin n)),
      let A := fun v => (univ.filter fun w => G.Adj v w).image (fun w => s(v,w))
      let W := fun v => A v \ M
      let P := fun v => (A v ∩ M).card % 2
      let R : Finset (Fin n × Fin n) := univ.filter fun (u,v) =>
        u < v ∧ G.Adj u v ∧ P u = P v
      let cost := fun (e : Fin n × Fin n) =>
        if s(e.1,e.2) ∈ M ∧ (A e.1).card ≠ (A e.2).card then 3 else (2 : ℤ)
      let cols := fun (e : Fin n × Fin n) =>
        (W e.1 ∪ W e.2).filter fun f => f ≠ s(e.1,e.2) ∨ (A e.1).card ≠ (A e.2).card
      let δ := fun S : Finset (Fin n × Fin n) =>
        (∑ e ∈ S, cost e) - (S.biUnion cols).card
      let C := fun X : Finset (Fin n) => R.filter fun e => e.1 ∈ X ∧ e.2 ∈ X
      (∀ X : Finset (Fin n), X.Nonempty → ∃ Y ⊂ X, δ (C X) ≤ δ (C Y) + 1) ∨
      (∃ level : Fin n × Fin n → ℕ, (∀ e ∈ R, level e < R.card) ∧ ∀ e ∈ R,
        let P := R.filter fun u => level u ≤ level e
        ∃ L ⊆ R.filter (fun u => level u < level e), ∃ f : Fin n × Fin n → Finset (Sym2 (Fin n)),
          (∀ u ∈ P, f u ⊆ cols u ∧ ((f u).card : ℤ) ≤ cost u) ∧
          (P : Set (Fin n × Fin n)).PairwiseDisjoint f ∧
          (∑ u ∈ P, (cost u - ((f u).card : ℤ))) ≤ δ L + 1) := by
    rcases Nat.even_or_odd n with he | ho
    · exact h2 n G he hg hk
    · exact h1 n G ho hg hk
  obtain ⟨M,h⟩ := cert
  refine ⟨M,?_⟩
  let A := fun v => (univ.filter fun w => G.Adj v w).image (fun w => s(v,w))
  let W := fun v => A v \ M
  let P := fun v => (A v ∩ M).card % 2
  let R : Finset (Fin n × Fin n) := univ.filter fun (u,v) =>
    u < v ∧ G.Adj u v ∧ P u = P v
  let cost := fun (e : Fin n × Fin n) =>
    if s(e.1,e.2) ∈ M ∧ (A e.1).card ≠ (A e.2).card then 3 else (2 : ℤ)
  let cols := fun (e : Fin n × Fin n) =>
    (W e.1 ∪ W e.2).filter fun f => f ≠ s(e.1,e.2) ∨ (A e.1).card ≠ (A e.2).card
  let δ := fun S : Finset (Fin n × Fin n) =>
    (∑ e ∈ S, cost e) - (S.biUnion cols).card
  have hw : ∀ e ∈ R, 2 ≤ cost e := by
    intro e _
    unfold cost
    split <;> decide
  rcases h with hv | hp
  · refine from_vertices R cost cols W hw (fun _ _ => filter_subset _ _) ?_ hv
    intro e _
    refine ⟨s(e.1,e.2),?_⟩
    intro z hz
    by_cases hh : z = s(e.1,e.2)
    · exact mem_insert.mpr (.inl hh)
    · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨hz,Or.inl hh⟩))
  · exact (certificate_iff R cost cols (fun e he => le_trans (by decide) (hw e he))).mp hp

end OMA.R_arxiv_2208_08809_R2_H2_R1
