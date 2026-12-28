import OMAStatements.S_brualdi_shen_directed_four_cycle_decomposition
import Mathlib

-- Credit: @thesky1231 with OpenAI Codex assistance.
-- SPDX-License-Identifier: Apache-2.0

/-!
# A finite support test for the Brualdi–Shen conjecture at height ten

The matching formulation follows the two-edge path observation in
Li and Wang, proof of Theorem 1.3, https://arxiv.org/abs/2612.27174 .
The orientation and cycle definitions are from @cenyejinxi's statement.
The eight-row enumeration described by @yuka30240 in board note 3250653
is related background. No eight-row result is assumed in this proof.

We prove that a bounded support test H1 on the 252 balanced column types
suffices for all widths at height ten. A local replacement must work for
every matching on the new column. If the distinct types have positive
total weight under a separating functional, one of its negative types
must occur twice in the actual table. The induction can therefore use
a replacement that needs this extra copy. The inductive step preserves
the signed transition counts, including when no column is inserted.

The supporting integer computation and proof of the finite test are at
https://github.com/thesky1231/math-research-notes/tree/main/brualdi-shen-ten .
They are separate from this Lean reduction. H1 is an explicit hypothesis
here, and H2 asks for the matching construction at the remaining sizes.
The Lean proof checks the passage to a partition of the actual arcs,
including uniqueness, and proves that the matrix criterion transposes.
-/

namespace FourCycles
open Finset
open scoped Classical

variable {R I : Type}

/-- A bijection matches the columns with one orientation of an ordered row
pair to the columns with the opposite orientation. -/
lemma couple [Fintype I] [DecidableEq R] (A : I → R → Bool)
    (f : I → R → R)
    (h : ∀ x y, (univ.filter (fun i => A i x = true ∧ f i x = y)).card =
      (univ.filter (fun i => A i y = true ∧ f i y = x)).card) :
    ∃ L : R → R → I → I → Prop,
      (∀ x y i j, L x y i j → (A i x = true ∧ f i x = y) ∧ (A j y = true ∧ f j y = x)) ∧
      (∀ x y i, (A i x = true ∧ f i x = y) → ∃! j, L x y i j) ∧
      ∀ x y j, (A j y = true ∧ f j y = x) → ∃! i, L x y i j := by
  let S (x y : R) := univ.filter (fun i => A i x = true ∧ f i x = y)
  let e (x y : R) : S x y ≃ S y x := Finset.equivOfCardEq (h x y)
  let L (x y : R) (i j : I) := ∃ k : S x y, k.val = i ∧ (e x y k).val = j
  refine ⟨L, ?_, ?_, ?_⟩
  · rintro x y i j ⟨k, rfl, rfl⟩
    exact ⟨(mem_filter.mp k.property).2, (mem_filter.mp (e x y k).property).2⟩
  · intro x y i hi
    let k : S x y := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    refine ⟨(e x y k).val, ⟨k, rfl, rfl⟩, ?_⟩
    rintro j ⟨z, hz, rfl⟩
    rw [show z = k from Subtype.ext hz]
  · intro x y j hj
    let k : S y x := ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    refine ⟨((e x y).symm k).val,
      ⟨(e x y).symm k, rfl, by rw [Equiv.apply_symm_apply]⟩, ?_⟩
    rintro i ⟨z, rfl, hz⟩
    have he : e x y z = k := Subtype.ext hz
    rw [← he, Equiv.symm_apply_apply]

/-- Each two-edge path from x to y through column i belongs to exactly one tile. -/
lemma unique_piece [LinearOrder R] (A : I → R → Bool)
    (f : I → R → R) (hf : ∀ i x, f i (f i x) = x ∧ A i (f i x) = !(A i x))
    (L : R → R → I → I → Prop)
    (hl : ∀ x y i, (A i x = true ∧ f i x = y) → ∃! j, L x y i j)
    (hr : ∀ x y j, (A j y = true ∧ f j y = x) → ∃! i, L x y i j)
    (x y : R) (i : I) (hi : (A i x = true ∧ f i x = y)) :
    ∃! t : {t : R × R × I × I // t.1 < t.2.1 ∧ L t.1 t.2.1 t.2.2.1 t.2.2.2}, ((t.val.1 = x ∧ t.val.2.1 = y ∧ t.val.2.2.1 = i) ∨
      (t.val.1 = y ∧ t.val.2.1 = x ∧ t.val.2.2.2 = i)) := by
  have hne : x ≠ y := by
    have := (hf i x).2
    rw [hi.2, hi.1] at this
    intro h
    rw [← h, hi.1] at this
    contradiction
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨j, hj, uniq⟩ := hl x y i hi
    refine ⟨⟨(x,y,i,j),h,hj⟩, Or.inl ⟨rfl,rfl,rfl⟩, ?_⟩
    rintro ⟨⟨a,b,k,l⟩,ht,hL⟩ hu
    change a < b at ht
    change L a b k l at hL
    change (a=x ∧ b=y ∧ k=i) ∨ (a=y ∧ b=x ∧ l=i) at hu
    rcases hu with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact Subtype.ext (by simp [uniq l hL])
    · exact (lt_asymm h ht).elim
  · obtain ⟨j, hj, uniq⟩ := hr y x i hi
    refine ⟨⟨(y,x,j,i),h,hj⟩, Or.inr ⟨rfl,rfl,rfl⟩, ?_⟩
    rintro ⟨⟨a,b,k,l⟩,ht,hL⟩ hu
    change a < b at ht
    change L a b k l at hL
    change (a=x ∧ b=y ∧ k=i) ∨ (a=y ∧ b=x ∧ l=i) at hu
    rcases hu with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact (lt_asymm h ht).elim
    · exact Subtype.ext (by simp [uniq k hL])

end FourCycles

namespace FourCycles
open Finset OMA.S_brualdi_shen_directed_four_cycle_decomposition
open scoped Classical
variable {R I V : Type}

lemma orientation
    (D : Digraph (R ⊕ I)) [DecidableRel D.Adj]
    (ho : IsOrientationOf D (completeBipartiteGraph R I)) :
    ((∀ x y, ¬ D.Adj ((Equiv.refl (R ⊕ I)) (.inl x)) ((Equiv.refl (R ⊕ I)) (.inl y))) ∧
      (∀ i j, ¬ D.Adj ((Equiv.refl (R ⊕ I)) (.inr i)) ((Equiv.refl (R ⊕ I)) (.inr j))) ∧
      (∀ x i, D.Adj ((Equiv.refl (R ⊕ I)) (.inl x)) ((Equiv.refl (R ⊕ I)) (.inr i)) ↔ (fun i x => decide (D.Adj (.inl x) (.inr i))) i x = true) ∧
      (∀ i x, D.Adj ((Equiv.refl (R ⊕ I)) (.inr i)) ((Equiv.refl (R ⊕ I)) (.inl x)) ↔ (fun i x => decide (D.Adj (.inl x) (.inr i))) i x = false)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h
    have := ho.1 _ _ h
    simp [completeBipartiteGraph] at this
  · intro i j h
    have := ho.1 _ _ h
    simp [completeBipartiteGraph] at this
  · intro x i
    simp
  · intro i x
    obtain ⟨h,h'⟩ := ho.2 (.inl x) (.inr i) (by simp [completeBipartiteGraph])
    simp only [Equiv.refl_apply, decide_eq_false_iff_not]
    exact ⟨fun h₁ h₂ => h' ⟨h₂,h₁⟩, fun h₁ => h.resolve_left h₁⟩

lemma flip_board {D : Digraph V} {e : (R ⊕ I) ≃ V} {A : I → R → Bool}
    (ha : ((∀ x y, ¬ D.Adj (e (.inl x)) (e (.inl y))) ∧
      (∀ i j, ¬ D.Adj (e (.inr i)) (e (.inr j))) ∧
      (∀ x i, D.Adj (e (.inl x)) (e (.inr i)) ↔ A i x = true) ∧
      (∀ i x, D.Adj (e (.inr i)) (e (.inl x)) ↔ A i x = false))) :
    ((∀ x y, ¬ D.Adj (((Equiv.sumComm I R).trans e) (.inl x)) (((Equiv.sumComm I R).trans e) (.inl y))) ∧
      (∀ i j, ¬ D.Adj (((Equiv.sumComm I R).trans e) (.inr i)) (((Equiv.sumComm I R).trans e) (.inr j))) ∧
      (∀ x i, D.Adj (((Equiv.sumComm I R).trans e) (.inl x)) (((Equiv.sumComm I R).trans e) (.inr i)) ↔ (fun x i => !(A i x)) i x = true) ∧
      (∀ i x, D.Adj (((Equiv.sumComm I R).trans e) (.inr i)) (((Equiv.sumComm I R).trans e) (.inl x)) ↔ (fun x i => !(A i x)) i x = false)) := by
  refine ⟨ha.2.1, ha.1, ?_, ?_⟩
  · intro i x
    change D.Adj (e (.inr i)) (e (.inl x)) ↔ (!(A i x)) = true
    rw [ha.2.2.2]
    cases A i x <;> decide
  · intro x i
    change D.Adj (e (.inl x)) (e (.inr i)) ↔ (!(A i x)) = false
    rw [ha.2.2.1]
    cases A i x <;> decide

lemma count_left [Fintype R] [Fintype V] (e : (R ⊕ I) ≃ V) (p : V → Prop) (q : R → Prop)
    [DecidablePred p] [DecidablePred q]
    (hl : ∀ x, p (e (.inl x)) ↔ q x) (hr : ∀ i, ¬ p (e (.inr i))) :
    (univ.filter p).card = (univ.filter q).card := by
  symm
  apply card_bij (fun x _ => e (.inl x))
  · exact fun x hx => mem_filter.mpr ⟨mem_univ _,(hl x).mpr (mem_filter.mp hx).2⟩
  · exact fun x _ y _ he => Sum.inl.inj (e.injective he)
  · intro v hv
    obtain ⟨x,rfl⟩ := e.surjective v
    have := (mem_filter.mp hv).2
    cases x with
    | inl a => exact ⟨a,mem_filter.mpr ⟨mem_univ _,(hl _).mp this⟩,rfl⟩
    | inr a => exact (hr _ this).elim

variable [Fintype R] [Fintype I] [Fintype V]

omit [Fintype I] in
lemma balanced_columns (D : Digraph V) [DecidableRel D.Adj]
    (e : (R ⊕ I) ≃ V) (A : I → R → Bool)
    (ha : ((∀ x y, ¬ D.Adj (e (.inl x)) (e (.inl y))) ∧
      (∀ i j, ¬ D.Adj (e (.inr i)) (e (.inr j))) ∧
      (∀ x i, D.Adj (e (.inl x)) (e (.inr i)) ↔ A i x = true) ∧
      (∀ i x, D.Adj (e (.inr i)) (e (.inl x)) ↔ A i x = false))) (hu : IsEulerian D) (i : I) :
    2 * (univ.filter (fun x => A i x = true)).card = Fintype.card R := by
  have he := hu (e (.inr i))
  unfold indegree outdegree at he
  rw [count_left e _ (fun x => A i x = true) (fun x => ha.2.2.1 x i) (fun j => ha.2.1 j i),
      count_left e _ (fun x => ¬ A i x = true) (fun x => by
        rw [ha.2.2.2]
        cases A i x <;> decide) (fun j => ha.2.1 i j)] at he
  have ht := card_filter_add_card_filter_not (s := univ) (fun x => A i x = true)
  rw [← he, card_univ] at ht
  omega

lemma balanced (D : Digraph V) [DecidableRel D.Adj]
    (e : (R ⊕ I) ≃ V) (A : I → R → Bool) (ha : ((∀ x y, ¬ D.Adj (e (.inl x)) (e (.inl y))) ∧
      (∀ i j, ¬ D.Adj (e (.inr i)) (e (.inr j))) ∧
      (∀ x i, D.Adj (e (.inl x)) (e (.inr i)) ↔ A i x = true) ∧
      (∀ i x, D.Adj (e (.inr i)) (e (.inl x)) ↔ A i x = false)))
    (hu : IsEulerian D) : ((∀ i, 2 * (univ.filter (fun x => A i x = true)).card = Fintype.card R) ∧
      (∀ x, 2 * (univ.filter (fun i => A i x = true)).card = Fintype.card I)) := by
  refine ⟨balanced_columns D e A ha hu, ?_⟩
  intro x
  have he := balanced_columns D _ _ (flip_board ha) hu x
  have ht := card_filter_add_card_filter_not (s := univ) (fun i => A i x = true)
  have eq : (univ.filter (fun i => (!A i x) = true)) =
      (univ.filter (fun i => ¬ A i x = true)) := by
    ext i
    cases h : A i x <;> simp [h]
  change 2 * (univ.filter (fun i => (!A i x) = true)).card = Fintype.card I at he
  rw [eq] at he
  rw [card_univ] at ht
  omega

end FourCycles

namespace FourCycles
open Finset OMA.S_brualdi_shen_directed_four_cycle_decomposition
open scoped Classical

variable {R I V : Type} {D : Digraph V} {A : I → R → Bool}
    {f : I → R → R} {e : (R ⊕ I) ≃ V}

lemma pair_endpoints (hf : ∀ i x, f i (f i x) = x ∧ A i (f i x) = !(A i x))
    {x y : R} {i : I} (h : (A i x = true ∧ f i x = y)) :
    A i y = false ∧ f i y = x := by
  have hh := hf i x
  rw [h.2, h.1] at hh
  exact ⟨hh.2,hh.1⟩

lemma tour_valid (ha : ((∀ x y, ¬ D.Adj (e (.inl x)) (e (.inl y))) ∧
      (∀ i j, ¬ D.Adj (e (.inr i)) (e (.inr j))) ∧
      (∀ x i, D.Adj (e (.inl x)) (e (.inr i)) ↔ A i x = true) ∧
      (∀ i x, D.Adj (e (.inr i)) (e (.inl x)) ↔ A i x = false)))
    (hf : ∀ i x, f i (f i x) = x ∧ A i (f i x) = !(A i x))
    (x y : R) (i j : I) (hne : x ≠ y)
    (h₁ : (A i x = true ∧ f i x = y)) (h₂ : (A j y = true ∧ f j y = x)) :
    IsDirectedFourCycle D (![e (.inl x), e (.inr i), e (.inl y), e (.inr j)]) := by
  have h₃ := pair_endpoints hf h₁
  have h₄ := pair_endpoints hf h₂
  have hij : i ≠ j := by
    rintro rfl
    have h0 := h₁.1
    rw [h₄.1] at h0
    contradiction
  constructor
  · intro k l
    fin_cases k <;> fin_cases l <;>
      simp [hne, hne.symm, hij, hij.symm, e.injective.eq_iff]
  · intro k
    fin_cases k
    · exact (ha.2.2.1 x i).mpr h₁.1
    · exact (ha.2.2.2 i y).mpr h₃.1
    · exact (ha.2.2.1 y j).mpr h₂.1
    · exact (ha.2.2.2 j x).mpr h₄.1

/-- Recover a two-edge path from either of its arcs. The two columns in
a tile carry opposite paths. -/
lemma arc_path (hf : ∀ i x, f i (f i x) = x ∧ A i (f i x) = !(A i x))
    (t : R × R × I × I)
    (h₁ : (A t.2.2.1 t.1 = true ∧ f t.2.2.1 t.1 = t.2.1))
    (h₂ : (A t.2.2.2 t.2.1 = true ∧ f t.2.2.2 t.2.1 = t.1))
    (x y : R) (i : I) (hi : (A i x = true ∧ f i x = y))
    (k : Fin 4)
    (h : (![e (.inl t.1), e (.inr t.2.2.1), e (.inl t.2.1), e (.inr t.2.2.2)] k = e (.inl x) ∧ ![e (.inl t.1), e (.inr t.2.2.1), e (.inl t.2.1), e (.inr t.2.2.2)] (k+1) = e (.inr i)) ∨
         (![e (.inl t.1), e (.inr t.2.2.1), e (.inl t.2.1), e (.inr t.2.2.2)] k = e (.inr i) ∧ ![e (.inl t.1), e (.inr t.2.2.1), e (.inl t.2.1), e (.inr t.2.2.2)] (k+1) = e (.inl y))) :
    ((t.1 = x ∧ t.2.1 = y ∧ t.2.2.1 = i) ∨
      (t.1 = y ∧ t.2.1 = x ∧ t.2.2.2 = i)) := by
  have hb := pair_endpoints hf hi
  fin_cases k
  · change (e (.inl t.1) = e (.inl x) ∧ e (.inr t.2.2.1) = e (.inr i)) ∨
      (e (.inl t.1) = e (.inr i) ∧ e (.inr t.2.2.1) = e (.inl y)) at h
    simp only [e.injective.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      false_and, or_false] at h
    exact Or.inl ⟨h.1, h₁.2.symm.trans (by rw [h.2,h.1,hi.2]), h.2⟩
  · change (e (.inr t.2.2.1) = e (.inl x) ∧ e (.inl t.2.1) = e (.inr i)) ∨
      (e (.inr t.2.2.1) = e (.inr i) ∧ e (.inl t.2.1) = e (.inl y)) at h
    simp only [e.injective.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      false_and, false_or] at h
    exact Or.inl ⟨(pair_endpoints hf h₁).2.symm.trans (by rw [h.1,h.2,hb.2]), h.2, h.1⟩
  · change (e (.inl t.2.1) = e (.inl x) ∧ e (.inr t.2.2.2) = e (.inr i)) ∨
      (e (.inl t.2.1) = e (.inr i) ∧ e (.inr t.2.2.2) = e (.inl y)) at h
    simp only [e.injective.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      false_and, or_false] at h
    exact Or.inr ⟨h₂.2.symm.trans (by rw [h.2,h.1,hi.2]), h.1, h.2⟩
  · change (e (.inr t.2.2.2) = e (.inl x) ∧ e (.inl t.1) = e (.inr i)) ∨
      (e (.inr t.2.2.2) = e (.inr i) ∧ e (.inl t.1) = e (.inl y)) at h
    simp only [e.injective.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      false_and, false_or] at h
    exact Or.inr ⟨h.2, (pair_endpoints hf h₂).2.symm.trans (by rw [h.1,h.2,hb.2]), h.1⟩

end FourCycles

namespace FourCycles
open Finset OMA.S_brualdi_shen_directed_four_cycle_decomposition
open scoped Classical
variable {R I V : Type} {D : Digraph V} {A : I → R → Bool}
    {f : I → R → R} {e : (R ⊕ I) ≃ V}

lemma edge_column (ha : ((∀ x y, ¬ D.Adj (e (.inl x)) (e (.inl y))) ∧
      (∀ i j, ¬ D.Adj (e (.inr i)) (e (.inr j))) ∧
      (∀ x i, D.Adj (e (.inl x)) (e (.inr i)) ↔ A i x = true) ∧
      (∀ i x, D.Adj (e (.inr i)) (e (.inl x)) ↔ A i x = false)))
    (hf : ∀ i x, f i (f i x) = x ∧ A i (f i x) = !(A i x))
    (u v : V) (uv : D.Adj u v) :
    ∃ x y i, (A i x = true ∧ f i x = y) ∧
     ((u = e (.inl x) ∧ v = e (.inr i)) ∨ (u = e (.inr i) ∧ v = e (.inl y))) := by
  obtain ⟨u,rfl⟩ := e.surjective u
  obtain ⟨v,rfl⟩ := e.surjective v
  rcases u with x|i <;> rcases v with y|j
  · exact (ha.1 x y uv).elim
  · exact ⟨x, f j x, j, ⟨(ha.2.2.1 x j).mp uv, rfl⟩, Or.inl ⟨rfl,rfl⟩⟩
  · have h := (hf i y).2
    rw [(ha.2.2.2 i y).mp uv] at h
    exact ⟨f i y, y, i, ⟨h,(hf i y).1⟩, Or.inr ⟨rfl,rfl⟩⟩
  · exact (ha.2.1 i j uv).elim

lemma tour_hits {t : R × R × I × I} {x y : R} {i : I} {u v : V}
    (ht : ((t.1 = x ∧ t.2.1 = y ∧ t.2.2.1 = i) ∨
      (t.1 = y ∧ t.2.1 = x ∧ t.2.2.2 = i)))
    (huv : (u = e (.inl x) ∧ v = e (.inr i)) ∨ (u = e (.inr i) ∧ v = e (.inl y))) :
    ∃ k : Fin 4, ![e (.inl t.1), e (.inr t.2.2.1), e (.inl t.2.1), e (.inr t.2.2.2)] k = u ∧ ![e (.inl t.1), e (.inr t.2.2.1), e (.inl t.2.1), e (.inr t.2.2.2)] (k+1) = v := by
  rcases ht with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    rcases huv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨0,rfl,rfl⟩
  · exact ⟨1,rfl,rfl⟩
  · exact ⟨2,rfl,rfl⟩
  · exact ⟨3,rfl,rfl⟩

lemma indexed_cover {T : Type} [Fintype T]
    (c : T → Fin 4 → V) (hc : ∀ t, IsDirectedFourCycle D (c t))
    (h : ∀ u v, D.Adj u v → ∃! t, ∃ k : Fin 4, c t k = u ∧ c t (k+1) = v) :
    HasDirectedFourCycleDecomposition D := by
  let g := Fintype.equivFin T
  refine ⟨Fintype.card T, fun a => c (g.symm a), fun a => hc _, ?_⟩
  intro u v uv
  obtain ⟨t,⟨k,hk,hl⟩,uniq⟩ := h u v uv
  refine ⟨(g t,k), ?_, ?_⟩
  · change c (g.symm (g t)) k = u ∧ c (g.symm (g t)) (k+1) = v
    rw [Equiv.symm_apply_apply]
    exact ⟨hk,hl⟩
  · rintro ⟨a,b⟩ ⟨hab,hba⟩
    have ht : g.symm a = t := uniq _ ⟨b,hab,hba⟩
    change c (g.symm a) b = u at hab
    rw [ht] at hab
    exact Prod.ext (by simpa using congrArg g ht) ((hc t).1 (hab.trans hk.symm))

/-- Turn the balanced pair counts into an arc partition. The uniqueness
argument also rules out listing a second copy of a rotated tour. -/
theorem decompose [Fintype R] [Fintype I] [LinearOrder R]
    (ha : ((∀ x y, ¬ D.Adj (e (.inl x)) (e (.inl y))) ∧
      (∀ i j, ¬ D.Adj (e (.inr i)) (e (.inr j))) ∧
      (∀ x i, D.Adj (e (.inl x)) (e (.inr i)) ↔ A i x = true) ∧
      (∀ i x, D.Adj (e (.inr i)) (e (.inl x)) ↔ A i x = false))) (hp : (∃ f : I → R → R,
      (∀ i x, f i (f i x) = x ∧ A i (f i x) = !(A i x)) ∧
      ∀ x y, (univ.filter (fun i => A i x = true ∧ f i x = y)).card =
             (univ.filter (fun i => A i y = true ∧ f i y = x)).card)) :
    HasDirectedFourCycleDecomposition D := by
  classical
  obtain ⟨f,hf,h⟩ := hp
  obtain ⟨L,hl,hr,hs⟩ := couple A f h
  let T := {t : R × R × I × I // t.1 < t.2.1 ∧ L t.1 t.2.1 t.2.2.1 t.2.2.2}
  apply indexed_cover (fun t : T => ![e (.inl t.val.1), e (.inr t.val.2.2.1), e (.inl t.val.2.1), e (.inr t.val.2.2.2)])
  · intro t
    have h := hl _ _ _ _ t.property.2
    exact tour_valid ha hf _ _ _ _ (ne_of_lt t.property.1) h.1 h.2
  · intro u v uv
    obtain ⟨x,y,i,hi,he⟩ := edge_column ha hf u v uv
    obtain ⟨t,ht,uniq⟩ := unique_piece A f hf L hr hs x y i hi
    refine ⟨t,tour_hits ht he, ?_⟩
    rintro t' ⟨k,h₁,h₂⟩
    have hh := hl _ _ _ _ t'.property.2
    apply uniq
    apply arc_path (e := e) hf _ hh.1 hh.2 x y i hi k
    exact he.imp (fun z => ⟨h₁.trans z.1, h₂.trans z.2⟩)
      (fun z => ⟨h₁.trans z.1, h₂.trans z.2⟩)

end FourCycles

namespace OMA.R_brualdi_shen_directed_four_cycle_decomposition_R1
open Finset
open scoped Classical

/-- A width-free finite test for ten rows.
A record consists of two to seven labelled columns A whose row sums agree
with those of zero or one column B. Every perfect transition matching on
B must lift to A with unchanged net transition counts. The extra column
in the second alternative is an additional copy of a type already in S.
All ten coefficients of the separating functional are bounded integers. -/
def H1 : Prop :=
  let valid := fun c : Fin 10 → Bool =>
    2*(univ.filter fun i => c i = true).card = 10
  let val := fun b : Bool => if b then (1 : ℤ) else -1
  let tr := fun (c : Fin 10 → Bool) (f : Fin 10 → Fin 10) =>
    ∀ x, f (f x) = x ∧ c (f x) = !(c x)
  let net := fun (c : Fin 10 → Bool) (f : Fin 10 → Fin 10) (x y : Fin 10) =>
    (if c x = true ∧ f x = y then (1 : ℤ) else 0) -
    (if c y = true ∧ f y = x then (1 : ℤ) else 0)
  let weight := fun (w : Fin 10 → Fin 100001) (c : Fin 10 → Bool) =>
    ∑ x, (w x).val * val (c x)
  let step := fun (S : Finset (Fin 10 → Bool)) (d : Option (Fin 10 → Bool)) =>
    ∃ (a : Fin 8) (b : Fin 2) (A : Fin a.val → Fin 10 → Bool)
      (B : Fin b.val → Fin 10 → Bool),
      2 ≤ a.val ∧
      (∀ c, (univ.filter (fun i => A i = c)).card ≤
        (if c ∈ S then 1 else 0) + (if d = some c then 1 else 0)) ∧
      (∀ i, valid (B i)) ∧
      (∀ x, (∑ i, val (A i x)) = ∑ i, val (B i x)) ∧
      ∀ f : Fin b.val → Fin 10 → Fin 10, (∀ i, tr (B i) (f i)) →
        ∃ g : Fin a.val → Fin 10 → Fin 10, (∀ i, tr (A i) (g i)) ∧
          ∀ x y, (∑ i, net (A i) (g i) x y) = ∑ i, net (B i) (f i) x y
  ∀ S : Finset (Fin 10 → Bool), S.Nonempty → (∀ c ∈ S, valid c) →
    step S none ∨
    ∃ w : Fin 10 → Fin 100001, 0 < ∑ c ∈ S, weight w c ∧
      ∀ c ∈ S, weight w c < 0 → step S (some c)

end OMA.R_brualdi_shen_directed_four_cycle_decomposition_R1

namespace FourCycles
open Finset
open scoped Classical
open OMA.R_brualdi_shen_directed_four_cycle_decomposition_R1

/-- Lift a bounded multiset of column types to actual column indices. -/
private theorem realize_indices {I J C : Type} [Fintype I] [Fintype J] [DecidableEq C]
    (A : I → C) (B : J → C)
    (le : ∀ c, (univ.filter fun j => B j = c).card ≤
      (univ.filter fun i => A i = c).card) :
    ∃ e : J ↪ I, ∀ j, A (e j) = B j := by
  classical
  have em (c : C) : ∃ e : {j // B j = c} ↪ {i // A i = c}, True := by
    have bound : Fintype.card {j // B j = c} ≤ Fintype.card {i // A i = c} := by
      rw [Fintype.card_subtype,Fintype.card_subtype]
      exact le c
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le bound
    exact ⟨f,trivial⟩
  choose f _ using em
  let g (j : J) := (f (B j) ⟨j,rfl⟩).val
  have hg (j : J) : A (g j) = B j := (f (B j) ⟨j,rfl⟩).property
  have rep (j : J) (c : C) (hc : B j = c) : g j = (f c ⟨j,hc⟩).val := by
    subst c; rfl
  have inj : Function.Injective g := by
    intro j k h
    have hk : B j = B k := (hg j).symm.trans ((congrArg A h).trans (hg k))
    rw [rep j _ hk,rep k _ rfl] at h
    exact congrArg Subtype.val ((f _).injective (Subtype.ext h))
  exact ⟨⟨g,inj⟩,hg⟩

private theorem sign_sum {I : Type} [Fintype I] (v : I → Bool)
    (h : 2*(univ.filter fun i => v i = true).card = Fintype.card I) :
    (∑ i, if v i then (1:ℤ) else -1) = 0 := by
  have count := card_filter_add_card_filter_not (s:=univ) (fun i => v i = true)
  rw [card_univ] at count
  rw [sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_neg_one]
  omega

/-- If one copy of each distinct column has positive weight and the
whole multiset has weight zero, a negative type must occur twice. -/
private theorem negative_copy {I C : Type} [Fintype I] [DecidableEq C]
    (A : I → C) (w : C → ℤ) (pos : 0 < ∑ c ∈ univ.image A, w c)
    (total : (∑ i, w (A i)) = 0) :
    ∃ c ∈ univ.image A, w c < 0 ∧ 2 ≤ (univ.filter fun i => A i = c).card := by
  classical
  by_contra h
  have lb (c : C) (hc : c ∈ univ.image A) :
      w c ≤ ∑ i ∈ univ.filter (fun i => A i = c), w (A i) := by
    let T := univ.filter fun i => A i = c
    have ne : T.Nonempty := by
      obtain ⟨i,hi,hic⟩ := mem_image.mp hc
      exact ⟨i,mem_filter.mpr ⟨hi,hic⟩⟩
    have ht : 1 ≤ T.card := card_pos.mpr ne
    have eq : (∑ i ∈ T, w (A i)) = (T.card:ℤ) * w c := by
      rw [←nsmul_eq_mul,←sum_const]
      exact sum_congr rfl fun _ hi => congrArg w (mem_filter.mp hi).2
    change w c ≤ ∑ i ∈ T, w (A i)
    rw [eq]
    rcases le_or_gt 0 (w c) with hw|hw
    · exact (one_mul (w c)).ge.trans (Int.mul_le_mul_of_nonneg_right (by omega) hw)
    have hsmall : ¬ 2 ≤ T.card := fun h' => h ⟨c,hc,hw,h'⟩
    rw [show T.card=1 by omega,Nat.cast_one,one_mul]
  have le := sum_le_sum lb
  rw [sum_fiberwise_of_maps_to (g:=A) (fun i hi => mem_image_of_mem A hi), total] at le
  exact (not_lt_of_ge le) pos

/-- Translate directed counts into additive integer charges. -/
private theorem count_equal {I : Type} [Fintype I]
    (A : I → Fin 10 → Bool) (f : I → Fin 10 → Fin 10) (x y : Fin 10) :
    (univ.filter (fun i => A i x = true ∧ f i x = y)).card =
      (univ.filter (fun i => A i y = true ∧ f i y = x)).card ↔
    (∑ i, ((if A i x = true ∧ f i x = y then (1 : ℤ) else 0) -
      (if A i y = true ∧ f i y = x then (1 : ℤ) else 0))) = 0 := by
  rw [sum_sub_distrib,←sum_filter,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,mul_one]
  omega

private theorem counts (finiteCheck : H1) {I : Type} [Fintype I] [Nonempty I]
    (A : I → Fin 10 → Bool)
    (valid : ∀ i, 2*(univ.filter fun x => A i x = true).card = 10)
    (rows : ∀ x, (∑ i, if A i x then (1 : ℤ) else -1) = 0) :
    let val := fun b : Bool => if b then (1 : ℤ) else -1
    let tr := fun (c : Fin 10 → Bool) (f : Fin 10 → Fin 10) =>
      ∀ x, f (f x) = x ∧ c (f x) = !(c x)
    let net := fun (c : Fin 10 → Bool) (f : Fin 10 → Fin 10) (x y : Fin 10) =>
      (if c x = true ∧ f x = y then (1 : ℤ) else 0) -
      (if c y = true ∧ f y = x then (1 : ℤ) else 0)
    ∃ (a : Fin 8) (b : Fin 2) (e : Fin a.val ↪ I) (B : Fin b.val → Fin 10 → Bool),
      2 ≤ a.val ∧
      (∀ i, 2*(univ.filter fun x => B i x = true).card = 10) ∧
      (∀ x, (∑ i, val (A (e i) x)) = ∑ i, val (B i x)) ∧
      ∀ f : Fin b.val → Fin 10 → Fin 10, (∀ i, tr (B i) (f i)) →
        ∃ g : Fin a.val → Fin 10 → Fin 10, (∀ i, tr (A (e i)) (g i)) ∧
          ∀ x y, (∑ i, net (A (e i)) (g i) x y) = ∑ i, net (B i) (f i) x y := by
  classical
  intro val tr net
  let S := univ.image A
  have mem (i : I) : A i ∈ S := mem_image_of_mem _ (mem_univ _)
  let admissible := fun c : Fin 10 → Bool =>
    2*(univ.filter fun i => c i = true).card = 10
  have ok (c) (hc : c ∈ S) : admissible c := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    exact valid i
  let step := fun (d : Option (Fin 10 → Bool)) =>
    ∃ (a : Fin 8) (b : Fin 2) (U : Fin a.val → Fin 10 → Bool)
      (B : Fin b.val → Fin 10 → Bool),
      2 ≤ a.val ∧
      (∀ c, (univ.filter (fun i => U i = c)).card ≤
        (if c ∈ S then 1 else 0) + (if d = some c then 1 else 0)) ∧
      (∀ i, admissible (B i)) ∧
      (∀ x, (∑ i, val (U i x)) = ∑ i, val (B i x)) ∧
      ∀ f : Fin b.val → Fin 10 → Fin 10, (∀ i, tr (B i) (f i)) →
        ∃ g : Fin a.val → Fin 10 → Fin 10, (∀ i, tr (U i) (g i)) ∧
          ∀ x y, (∑ i, net (U i) (g i) x y) = ∑ i, net (B i) (f i) x y
  have hstep : ∃ d, step d ∧ ∀ c,
      (if c ∈ S then 1 else 0) + (if d = some c then 1 else 0) ≤
        (univ.filter (fun i => A i = c)).card := by
    have one (c : Fin 10 → Bool) :
        (if c ∈ S then 1 else 0) ≤ (univ.filter (fun i => A i = c)).card := by
      by_cases h : c ∈ S
      · rw [if_pos h]
        obtain ⟨i,hi,he⟩ := mem_image.mp h
        exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
      exact (if_neg h).le.trans (Nat.zero_le _)
    rcases finiteCheck S (univ_nonempty.image A) ok with direct|⟨w,pos,usable⟩
    · exact ⟨none,direct,fun c => by simpa using one c⟩
    let score := fun c : Fin 10 → Bool => ∑ x, (w x).val * val (c x)
    have ht : (∑ i, score (A i)) = 0 := by
      unfold score
      rw [sum_comm]
      apply sum_eq_zero
      intro x _
      rw [←mul_sum,show (∑ i, val (A i x)) = 0 from rows x,mul_zero]
    obtain ⟨x,hx,hneg,two⟩ := negative_copy A score pos ht
    refine ⟨some x,usable x hx hneg,fun c => ?_⟩
    by_cases eq : x=c
    · subst c
      simpa [show x ∈ S from hx] using two
    simpa [eq] using one c
  obtain ⟨d,⟨a,b,U,B,ha,hU,hB,hs,matchings⟩,enough⟩ := hstep
  obtain ⟨e,he⟩ := realize_indices A U (fun c => (hU c).trans (enough c))
  have eq : U = fun i => A (e i) := funext (fun i => (he i).symm)
  subst U
  exact ⟨a,b,e,B,ha,hB,hs,matchings⟩

set_option maxHeartbeats 900000 in
private theorem lift_ten (finiteCheck : H1) (n : ℕ) :
    ∀ {I : Type} [Fintype I], Fintype.card I = n →
      ∀ A : I → Fin 10 → Bool,
      (∀ i, 2*(univ.filter fun x => A i x = true).card = 10) →
      (∀ x, (∑ i, if A i x then (1 : ℤ) else -1) = 0) →
      (∃ f : I → (Fin 10) → (Fin 10),
      (∀ i x, f i (f i x) = x ∧ A i (f i x) = !(A i x)) ∧
      ∀ x y, (univ.filter (fun i => A i x = true ∧ f i x = y)).card =
             (univ.filter (fun i => A i y = true ∧ f i y = x)).card) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro I inst hn A valid rows
    cases isEmpty_or_nonempty I with
    | inl h =>
      exact ⟨fun i => isEmptyElim i,fun i => isEmptyElim i,by simp⟩
    | inr h =>
      obtain ⟨a,b,e,B,ha,hB,hs,transfer⟩ := counts finiteCheck A valid rows
      let J := {i : I // i ∉ Set.range e}
      let iso : Fin a.val ⊕ J ≃ I :=
        (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl J)).trans
          (Equiv.sumCompl (fun i => i ∈ Set.range e))
      let D : Fin b.val ⊕ J → Fin 10 → Bool := Sum.elim B (fun j => A j.val)
      have smaller : Fintype.card (Fin b.val ⊕ J) < n := by
        have hcard := Fintype.card_congr iso
        rw [Fintype.card_sum,Fintype.card_fin] at hcard ⊢
        omega
      have valid' (i : Fin b.val ⊕ J) :
          2*(univ.filter fun x => D i x = true).card = 10 := by
        cases i with
        | inl i => exact hB i
        | inr j => exact valid j.val
      have rows' (x : Fin 10) : (∑ i, if D i x then (1 : ℤ) else -1) = 0 := by
        have h := rows x
        rw [←iso.sum_comp (fun i => if A i x then (1 : ℤ) else -1),Fintype.sum_sum_type] at h
        change (∑ i, if A (e i) x then (1 : ℤ) else -1) +
          (∑ j : J, if A j.val x then (1 : ℤ) else -1) = 0 at h
        rw [hs] at h
        rw [Fintype.sum_sum_type]
        exact h
      obtain ⟨f,hf,bal⟩ := ih _ smaller rfl D valid' rows'
      obtain ⟨g,hg,net⟩ := transfer (fun j => f (Sum.inl j)) (fun j => hf (Sum.inl j))
      let F : Fin a.val ⊕ J → Fin 10 → Fin 10 :=
        Sum.elim g (fun j => f (Sum.inr j))
      let G := fun i => F (iso.symm i)
      have fg (p : Fin a.val ⊕ J) : G (iso p) = F p := by simp [G]
      refine ⟨G,?_,?_⟩
      · intro i x
        obtain ⟨p,rfl⟩ := iso.surjective i
        rw [fg]
        cases p with
        | inl j => exact hg j x
        | inr j => exact hf (Sum.inr j) x
      intro x y
      apply (count_equal A G x y).mpr
      let q := fun (c : Fin 10 → Bool) (p : Fin 10 → Fin 10) =>
        (if c x = true ∧ p x = y then (1 : ℤ) else 0) -
        (if c y = true ∧ p y = x then (1 : ℤ) else 0)
      have heq : (∑ i, q (A (e i)) (g i)) =
          ∑ j, q (B j) (f (Sum.inl j)) := net x y
      change (∑ i, q (A i) (G i)) = 0
      rw [←iso.sum_comp (fun i => q (A i) (G i))]
      simp only [fg,Fintype.sum_sum_type]
      change (∑ i, q (A (e i)) (g i)) +
        (∑ j : J, q (A j.val) (f (Sum.inr j))) = 0
      rw [heq]
      have hq : (∑ i, q (D i) (f i)) = 0 := (count_equal D f x y).mp (bal x y)
      rw [Fintype.sum_sum_type] at hq
      exact hq

/-- The finite support check implies the matching theorem at height ten
for every finite column type, including the empty one. -/
theorem ten (finiteCheck : H1) {I : Type} [Fintype I] (A : I → Fin 10 → Bool)
    (ha : ((∀ i, 2 * (univ.filter (fun x => A i x = true)).card = Fintype.card (Fin 10)) ∧
      (∀ x, 2 * (univ.filter (fun i => A i x = true)).card = Fintype.card I))) : (∃ f : I → (Fin 10) → (Fin 10),
      (∀ i x, f i (f i x) = x ∧ A i (f i x) = !(A i x)) ∧
      ∀ x y, (univ.filter (fun i => A i x = true ∧ f i x = y)).card =
             (univ.filter (fun i => A i y = true ∧ f i y = x)).card) :=
  lift_ten finiteCheck _ rfl A
    (fun i => by simpa only [Fintype.card_fin] using ha.1 i)
    (fun x => sign_sum _ (ha.2 x))

end FourCycles

namespace FourCycles
open Finset
open scoped Classical
variable {R I : Type}

/-- Make the two reverse choices consistent by ordering the rows. -/
lemma coupled_paths [LinearOrder R] [Fintype I]
    {A : I → R → Bool} {f : I → R → R}
    (hf : ∀ i x, f i (f i x) = x ∧ A i (f i x) = !(A i x))
    (h : ∀ x y, (univ.filter (fun i => A i x = true ∧ f i x = y)).card =
      (univ.filter (fun i => A i y = true ∧ f i y = x)).card) :
    ∃ K : R → R → I → I → Prop,
      (∀ x y i j, K x y i j → (A j y = true ∧ f j y = x)) ∧
      (∀ x y i j, K x y i j → K y x j i) ∧
      (∀ x y i, (A i x = true ∧ f i x = y) → ∃! j, K x y i j) := by
  obtain ⟨L, hl, hr, hs⟩ := couple A f h
  let K (x y : R) (i j : I) := (x < y ∧ L x y i j) ∨ (y < x ∧ L y x j i)
  refine ⟨K, ?_, fun _ _ _ _ hk => Or.symm hk, ?_⟩
  · intro x y i j h₁
    rcases h₁ with ⟨_,h₁⟩|⟨_,h₁⟩
    · exact (hl _ _ _ _ h₁).2
    · exact (hl _ _ _ _ h₁).1
  · intro x y i hi
    have hne : x ≠ y := by
      intro e
      have h' := (pair_endpoints hf hi).1
      rw [← e,hi.1] at h'
      contradiction
    rcases lt_or_gt_of_ne hne with h'|h'
    · simpa [K,h',not_lt.mpr h'.le] using hr x y i hi
    · simpa [K,h',not_lt.mpr h'.le] using hs y x i hi

/-- The pairing certificate can be read in either direction. This lets
the induction split along either axis, in any order. -/
theorem transpose [LinearOrder R] [DecidableEq I] [Fintype R] [Fintype I]
    {A : I → R → Bool} (hp : (∃ f : I → R → R,
      (∀ i x, f i (f i x) = x ∧ A i (f i x) = !(A i x)) ∧
      ∀ x y, (univ.filter (fun i => A i x = true ∧ f i x = y)).card =
             (univ.filter (fun i => A i y = true ∧ f i y = x)).card)) :
    (∃ f : R → I → I,
      (∀ i x, f i (f i x) = x ∧ (fun x i => A i x) i (f i x) = !((fun x i => A i x) i x)) ∧
      ∀ x y, (univ.filter (fun i => (fun x i => A i x) i x = true ∧ f i x = y)).card =
             (univ.filter (fun i => (fun x i => A i x) i y = true ∧ f i y = x)).card) := by
  classical
  obtain ⟨f,hf,h⟩ := hp
  obtain ⟨K,back,rev,uniq⟩ := coupled_paths hf h
  let a (x : R) (i : I) := if A i x then x else f i x
  let b (x : R) (i : I) := if A i x then f i x else x
  have loc (x : R) (i : I) : (A i (a x i) = true ∧ f i (a x i) = (b x i)) := by
    cases h₀ : A i x <;> simp [a,b,h₀,(hf i x).1,(hf i x).2]
  choose g hg using (fun x i => (uniq _ _ _ (loc x i)).exists)
  have opp (x : R) (i : I) :
      f (g x i) x = f i x ∧ A (g x i) x = !(A i x) := by
    have hb := back _ _ _ _ (hg x i)
    have ha := pair_endpoints hf hb
    cases h₀ : A i x with
    | true =>
      simp only [a, b, h₀, if_true] at ha
      exact ⟨ha.2,ha.1⟩
    | false =>
      simp only [a,b,h₀,Bool.false_eq_true,if_false] at hb
      exact ⟨hb.2,hb.1⟩
  have inv (x : R) (i : I) : g x (g x i) = i := by
    have he : a x (g x i) = b x i := by
      cases hh : A i x <;> simp [a,b,(opp x i).1,(opp x i).2,hh]
    have he' : b x (g x i) = a x i := by
      cases hh : A i x <;> simp [a,b,(opp x i).1,(opp x i).2,hh]
    have heq := hg x (g x i)
    rw [he,he'] at heq
    exact (uniq _ _ _ (back _ _ _ _ (hg x i))).unique heq (rev _ _ _ _ (hg x i))
  have same (x : R) (i : I) : g (f i x) i = g x i := by
    have he : a (f i x) i = a x i := by
      cases hh : A i x <;> simp [a,(hf i x).1,(hf i x).2,hh]
    have he' : b (f i x) i = b x i := by
      cases hh : A i x <;> simp [b,(hf i x).1,(hf i x).2,hh]
    have h' := hg (f i x) i
    rw [he,he'] at h'
    exact (uniq _ _ _ (loc x i)).unique h' (hg x i)
  refine ⟨g,fun x i => ⟨inv x i,(opp x i).2⟩, ?_⟩
  have le (i j : I) : (univ.filter (fun x => A i x = true ∧ g x i = j)).card ≤
      (univ.filter (fun x => A j x = true ∧ g x j = i)).card := by
    apply card_le_card_of_injOn (f i)
    · intro x hx
      obtain ⟨hp, rfl⟩ := (mem_filter.mp hx).2
      have ht := (opp (f i x) i).2
      rw [same,(hf i x).2,hp] at ht
      have hi := inv (f i x) i
      rw [same x i] at hi
      exact mem_filter.mpr ⟨mem_univ _,ht,hi⟩
    · exact (show Function.Involutive (f i) from fun x => (hf i x).1).injective.injOn
  intro i j
  exact Nat.le_antisymm (le i j) (le j i)

end FourCycles

namespace OMA.R_brualdi_shen_directed_four_cycle_decomposition_R1
open Finset FourCycles OMA.S_brualdi_shen_directed_four_cycle_decomposition
open scoped Classical

/-- Remaining sizes, in a single order. The task is to choose involutions
on the rows, one per column. No cycle indexing or digraph is needed here. -/
def H2 : Prop :=
  ∀ m n : ℕ, 0 < m → m ≤ n → m ≠ 10 → n ≠ 10 → Even m → Even n →
    ∀ A : Fin n → Fin m → Bool,
      (∀ i, 2 * (univ.filter (fun x => A i x = true)).card = m) →
      (∀ x, 2 * (univ.filter (fun i => A i x = true)).card = n) →
      ∃ f : Fin n → Fin m → Fin m, (∀ i x, f i (f i x) = x ∧ A i (f i x) = !(A i x)) ∧
        ∀ x y, (univ.filter (fun i => A i x = true ∧ f i x = y)).card =
               (univ.filter (fun i => A i y = true ∧ f i y = x)).card

/-- Only the bounded test is required at height ten, for every width. -/
theorem ten_rows (finiteCheck : H1) (n : ℕ)
    (D : Digraph (Fin 10 ⊕ Fin n)) [DecidableRel D.Adj]
    (ho : IsOrientationOf D (completeBipartiteGraph (Fin 10) (Fin n)))
    (he : IsEulerian D) : HasDirectedFourCycleDecomposition D := by
  have h := FourCycles.orientation D ho
  exact decompose h (ten finiteCheck _ (balanced D _ _ h he))

theorem all_tables (h₁ : H1) (h₂ : H2) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Fin n → Fin m → Bool) (ha : ((∀ i, 2 * (univ.filter (fun x => A i x = true)).card = Fintype.card (Fin m)) ∧
      (∀ x, 2 * (univ.filter (fun i => A i x = true)).card = Fintype.card (Fin n)))) : (∃ f : (Fin n) → (Fin m) → (Fin m),
      (∀ i x, f i (f i x) = x ∧ A i (f i x) = !(A i x)) ∧
      ∀ x y, (univ.filter (fun i => A i x = true ∧ f i x = y)).card =
             (univ.filter (fun i => A i y = true ∧ f i y = x)).card) := by
  have hb : ((∀ i, 2 * (univ.filter (fun x => (fun x i => A i x) i x = true)).card = Fintype.card (Fin n)) ∧
      (∀ x, 2 * (univ.filter (fun i => (fun x i => A i x) i x = true)).card = Fintype.card (Fin m))) := ⟨ha.2,ha.1⟩
  by_cases m₀ : m = 10
  · subst m
    exact ten h₁ _ ha
  by_cases n₀ : n = 10
  · subst n
    exact FourCycles.transpose (ten h₁ _ hb)
  have l := ha.1
  have r := ha.2
  simp only [Fintype.card_fin] at l r
  have em : Even m := by
    have h := l ⟨0,hn⟩
    exact ⟨_,by rw [← h,two_mul]⟩
  have en : Even n := by
    have h := r ⟨0,hm⟩
    exact ⟨_,by rw [← h,two_mul]⟩
  rcases le_total m n with h|h
  · exact h₂ m n hm h m₀ n₀ em en A l r
  · exact FourCycles.transpose (A := fun x i => A i x)
      (h₂ n m hn h n₀ m₀ en em _ r l)

theorem main : H1 → H2 → type_of% @OMA.S_brualdi_shen_directed_four_cycle_decomposition.main := by
  intro h₁ h₂ m n hm hn D _ ho he
  have h := FourCycles.orientation D ho
  exact decompose h (all_tables h₁ h₂ m n hm hn _ (balanced D _ _ h he))

end OMA.R_brualdi_shen_directed_four_cycle_decomposition_R1
