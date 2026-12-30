import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H3_R2_H1_R1

/-
Proof of Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H3.R2.H1.R1.H1.
Every bridgeless multigraph on at most 9 vertices has a 4-nowhere-zero flow
(a cover of all edges by two even subgraphs S, T). For a graph on at most 10
vertices with a nontrivial 3-edge-cut W, contracting W and W^c produces two
bridgeless multigraphs on at most 9 vertices; gluing their 2-even-subgraph
covers across the 3-edge-cut yields an even-subgraph cover (S, T, empty, empty)
satisfying the 4-even-subgraph excess inequality, contradicting the hypothesis.
-/

open Finset SimpleGraph Arxiv.«2607.06396»
open scoped Classical

namespace FourFlowLeNine

section Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def cutSet (u v : E → V) (A : Finset V) : Finset E :=
  Finset.univ.filter fun e => (u e ∈ A) ≠ (v e ∈ A)

def Bridgeless (u v : E → V) : Prop :=
  ∀ A : Finset V, (cutSet u v A).card ≠ 1

def incCount (u v : E → V) (S : Finset E) (x : V) : ℕ :=
  (S.filter fun e => u e = x).card + (S.filter fun e => v e = x).card

def IsEvenSet (u v : E → V) (S : Finset E) : Prop :=
  ∀ x : V, Even (incCount u v S x)

def HasFourFlow (u v : E → V) : Prop :=
  ∃ S T : Finset E, IsEvenSet u v S ∧ IsEvenSet u v T ∧ S ∪ T = Finset.univ

omit [DecidableEq E] in
lemma cutSet_compl (u v : E → V) (A : Finset V) :
    cutSet u v Aᶜ = cutSet u v A := by
  ext e
  simp only [cutSet, mem_filter, mem_univ, true_and, mem_compl]
  tauto

lemma card_symmDiff_add_two_inter {α : Type*} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have h1 : symmDiff A B = (A \ B) ∪ (B \ A) := by
    ext x
    simp only [Finset.mem_symmDiff, mem_union, mem_sdiff]
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (mem_sdiff.mp hy).2 (mem_sdiff.mp hx).1
  rw [h1, card_union_of_disjoint hdisj]
  have hA : (A \ B).card + (A ∩ B).card = A.card := card_sdiff_add_card_inter A B
  have hB : (B \ A).card + (B ∩ A).card = B.card := card_sdiff_add_card_inter B A
  rw [inter_comm] at hB
  omega

lemma filter_symmDiff {α : Type*} [DecidableEq α] (A B : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (symmDiff A B).filter p = symmDiff (A.filter p) (B.filter p) := by
  ext x
  simp only [mem_filter, Finset.mem_symmDiff]
  tauto

omit [Fintype V] [Fintype E] in
lemma isEvenSet_symmDiff {u v : E → V} {S T : Finset E}
    (hS : IsEvenSet u v S) (hT : IsEvenSet u v T) :
    IsEvenSet u v (symmDiff S T) := by
  intro x
  obtain ⟨a, ha⟩ := hS x
  obtain ⟨b, hb⟩ := hT x
  have hu := card_symmDiff_add_two_inter (S.filter fun e => u e = x) (T.filter fun e => u e = x)
  have hv := card_symmDiff_add_two_inter (S.filter fun e => v e = x) (T.filter fun e => v e = x)
  rw [← filter_symmDiff] at hu hv
  have hsum : incCount u v (symmDiff S T) x +
      2 * ((S.filter fun e => u e = x) ∩ (T.filter fun e => u e = x)).card +
      2 * ((S.filter fun e => v e = x) ∩ (T.filter fun e => v e = x)).card =
      incCount u v S x + incCount u v T x := by
    unfold incCount
    omega
  rw [ha, hb] at hsum
  refine ⟨a + b - ((S.filter fun e => u e = x) ∩ (T.filter fun e => u e = x)).card -
    ((S.filter fun e => v e = x) ∩ (T.filter fun e => v e = x)).card, ?_⟩
  omega

omit [Fintype V] in
lemma hasFourFlow_of_equiv {V' E' : Type} [DecidableEq V'] [Fintype E'] [DecidableEq E']
    {u v : E → V} {u' v' : E' → V'} (eV : V ≃ V') (eE : E ≃ E')
    (hu : ∀ e, u' (eE e) = eV (u e)) (hv : ∀ e, v' (eE e) = eV (v e))
    (h : HasFourFlow u' v') : HasFourFlow u v := by
  obtain ⟨S', T', hS', hT', hcov'⟩ := h
  have hpre : ∀ (X' : Finset E'), IsEvenSet u' v' X' →
      IsEvenSet u v (X'.preimage eE eE.injective.injOn) := by
    intro X' hX' x
    have h1 : ((X'.preimage eE eE.injective.injOn).filter fun e => u e = x).card =
        (X'.filter fun e' => u' e' = eV x).card := by
      refine Finset.card_bij (fun e _ => eE e) ?_ ?_ ?_
      · intro e he
        simp only [mem_filter, mem_preimage] at he ⊢
        exact ⟨he.1, by rw [hu, he.2]⟩
      · intro a _ b _ hab; exact eE.injective hab
      · intro e' he'
        simp only [mem_filter] at he'
        refine ⟨eE.symm e', ?_, eE.apply_symm_apply e'⟩
        simp only [mem_filter, mem_preimage, eE.apply_symm_apply]
        refine ⟨he'.1, eV.injective ?_⟩
        rw [← hu, eE.apply_symm_apply, he'.2]
    have h2 : ((X'.preimage eE eE.injective.injOn).filter fun e => v e = x).card =
        (X'.filter fun e' => v' e' = eV x).card := by
      refine Finset.card_bij (fun e _ => eE e) ?_ ?_ ?_
      · intro e he
        simp only [mem_filter, mem_preimage] at he ⊢
        exact ⟨he.1, by rw [hv, he.2]⟩
      · intro a _ b _ hab; exact eE.injective hab
      · intro e' he'
        simp only [mem_filter] at he'
        refine ⟨eE.symm e', ?_, eE.apply_symm_apply e'⟩
        simp only [mem_filter, mem_preimage, eE.apply_symm_apply]
        refine ⟨he'.1, eV.injective ?_⟩
        rw [← hv, eE.apply_symm_apply, he'.2]
    unfold incCount; rw [h1, h2]; exact hX' (eV x)
  refine ⟨S'.preimage eE eE.injective.injOn, T'.preimage eE eE.injective.injOn,
    hpre S' hS', hpre T' hT', ?_⟩
  ext e
  simp only [mem_union, mem_preimage, mem_univ, iff_true]
  have : eE e ∈ S' ∪ T' := by rw [hcov']; exact mem_univ _
  simpa only [mem_union] using this

omit [Fintype V] [Fintype E] in
lemma incCount_insert_one {u v : E → V} {S : Finset E} {e0 : E} (he0 : e0 ∉ S) (x : V) :
    incCount u v (insert e0 S) x =
      incCount u v S x + (if u e0 = x then 1 else 0) + (if v e0 = x then 1 else 0) := by
  have h1 : ((insert e0 S).filter fun e => u e = x).card =
      (S.filter fun e => u e = x).card + (if u e0 = x then 1 else 0) := by
    rw [filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (fun hm => he0 (mem_filter.mp hm).1)]
    · simp
  have h2 : ((insert e0 S).filter fun e => v e = x).card =
      (S.filter fun e => v e = x).card + (if v e0 = x then 1 else 0) := by
    rw [filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (fun hm => he0 (mem_filter.mp hm).1)]
    · simp
  unfold incCount; omega

omit [Fintype V] [Fintype E] in
lemma incCount_insert_pair {u v : E → V} {S : Finset E} {e1 e2 : E}
    (hne : e1 ≠ e2) (he1 : e1 ∉ S) (he2 : e2 ∉ S)
    (hpar : s(u e1, v e1) = s(u e2, v e2)) (hS : IsEvenSet u v S) :
    IsEvenSet u v (insert e1 (insert e2 S)) := by
  intro x
  have hne1 : e1 ∉ insert e2 S := fun h => by
    rcases mem_insert.mp h with rfl | h'
    · exact hne rfl
    · exact he1 h'
  rw [incCount_insert_one hne1, incCount_insert_one he2]
  have hpair : (if u e1 = x then 1 else 0) + (if v e1 = x then 1 else 0) =
      (if u e2 = x then 1 else 0) + (if v e2 = x then 1 else 0) := by
    rcases Sym2.eq_iff.mp hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; omega
  obtain ⟨k, hk⟩ := hS x
  refine ⟨k + (if u e2 = x then 1 else 0) + (if v e2 = x then 1 else 0), ?_⟩
  omega

omit [Fintype V] [Fintype E] in
lemma isEvenSet_pair {u v : E → V} {e1 e2 : E}
    (hne : e1 ≠ e2) (hpar : s(u e1, v e1) = s(u e2, v e2)) :
    IsEvenSet u v {e1, e2} := by
  have h0 : IsEvenSet u v ∅ := fun x => ⟨0, by simp [incCount]⟩
  simpa using incCount_insert_pair hne (by simp) (by simp) hpar h0

omit [Fintype V] [Fintype E] in
lemma incCount_insert_loop {u v : E → V} {S : Finset E} {e0 : E}
    (he0 : e0 ∉ S) (hloop : u e0 = v e0) (hS : IsEvenSet u v S) :
    IsEvenSet u v (insert e0 S) := by
  intro x
  rw [incCount_insert_one he0, hloop]
  obtain ⟨k, hk⟩ := hS x
  refine ⟨k + (if v e0 = x then 1 else 0), ?_⟩
  omega

lemma card_filter_triple {α : Type*} [DecidableEq α] (a1 a2 a3 : α)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) (X : Finset α) :
    (({a1, a2, a3} : Finset α).filter (· ∈ X)).card =
      (if a1 ∈ X then 1 else 0) + (if a2 ∈ X then 1 else 0) + (if a3 ∈ X then 1 else 0) := by
  have h1 : a1 ∉ ({a2, a3} : Finset α) := by simp [h12, h13]
  have h2 : a2 ∉ ({a3} : Finset α) := by simp [h23]
  have h1f : a1 ∉ ({a2, a3} : Finset α).filter (· ∈ X) := fun h => h1 (mem_filter.mp h).1
  have h2f : a2 ∉ ({a3} : Finset α).filter (· ∈ X) := fun h => h2 (mem_filter.mp h).1
  rw [filter_insert, filter_insert, filter_singleton]
  have c3 : (if a3 ∈ X then ({a3} : Finset α) else ∅).card = if a3 ∈ X then 1 else 0 := by
    split_ifs <;> simp
  have c2 : (if a2 ∈ X then insert a2 (if a3 ∈ X then ({a3} : Finset α) else ∅)
      else (if a3 ∈ X then ({a3} : Finset α) else ∅)).card =
      (if a2 ∈ X then 1 else 0) + (if a3 ∈ X then 1 else 0) := by
    by_cases ha2 : a2 ∈ X
    · rw [if_pos ha2, if_pos ha2, card_insert_of_notMem (by
        intro hm; apply h2f; rw [filter_singleton]; exact hm), c3]; omega
    · rw [if_neg ha2, if_neg ha2, c3]; omega
  by_cases ha1 : a1 ∈ X
  · rw [if_pos ha1, if_pos ha1, card_insert_of_notMem (by
      intro hm; apply h1f; rw [filter_insert, filter_singleton]; exact hm), c2]; omega
  · rw [if_neg ha1, if_neg ha1, c2]; omega

lemma card_filter_pair {α : Type*} [DecidableEq α] (a1 a2 : α)
    (h12 : a1 ≠ a2) (X : Finset α) :
    (({a1, a2} : Finset α).filter (· ∈ X)).card =
      (if a1 ∈ X then 1 else 0) + (if a2 ∈ X then 1 else 0) := by
  have h1 : a1 ∉ ({a2} : Finset α) := by simp [h12]
  have h1f : a1 ∉ ({a2} : Finset α).filter (· ∈ X) := fun h => h1 (mem_filter.mp h).1
  rw [filter_insert, filter_singleton]
  have c2 : (if a2 ∈ X then ({a2} : Finset α) else ∅).card = if a2 ∈ X then 1 else 0 := by
    split_ifs <;> simp
  by_cases ha1 : a1 ∈ X
  · rw [if_pos ha1, if_pos ha1, card_insert_of_notMem (by
      intro hm; apply h1f; rw [filter_singleton]; exact hm), c2]; omega
  · rw [if_neg ha1, if_neg ha1, c2]; omega

lemma bool_triple_even_two (s1 s2 s3 t1 t2 t3 : Bool)
    (hs : Even ((if s1 then 1 else 0) + (if s2 then 1 else 0) + (if s3 then 1 else 0)))
    (ht : Even ((if t1 then 1 else 0) + (if t2 then 1 else 0) + (if t3 then 1 else 0)))
    (hc1 : s1 = true ∨ t1 = true) (hc2 : s2 = true ∨ t2 = true) (hc3 : s3 = true ∨ t3 = true) :
    (if s1 then 1 else 0) + (if s2 then 1 else 0) + (if s3 then 1 else 0) = 2 ∧
    (if t1 then 1 else 0) + (if t2 then 1 else 0) + (if t3 then 1 else 0) = 2 := by
  cases s1 <;> cases s2 <;> cases s3 <;> cases t1 <;> cases t2 <;> cases t3 <;>
    simp_all <;> norm_num at *

lemma bool_triple_pick (s1 s2 s3 t1 t2 t3 p1 p2 p3 : Bool)
    (hs : (if s1 then 1 else 0) + (if s2 then 1 else 0) + (if s3 then 1 else 0) = 2)
    (ht : (if t1 then 1 else 0) + (if t2 then 1 else 0) + (if t3 then 1 else 0) = 2)
    (hc1 : s1 = true ∨ t1 = true) (hc2 : s2 = true ∨ t2 = true) (hc3 : s3 = true ∨ t3 = true)
    (hp : (if p1 then 1 else 0) + (if p2 then 1 else 0) + (if p3 then 1 else 0) = 2) :
    (s1 = p1 ∧ s2 = p2 ∧ s3 = p3) ∨
    (t1 = p1 ∧ t2 = p2 ∧ t3 = p3) ∨
    (xor s1 t1 = p1 ∧ xor s2 t2 = p2 ∧ xor s3 t3 = p3) := by
  cases s1 <;> cases s2 <;> cases s3 <;> cases t1 <;> cases t2 <;> cases t3 <;>
    cases p1 <;> cases p2 <;> cases p3 <;> simp_all

lemma bool_pair_pick (s1 t1 s2 t2 : Bool)
    (hc1 : s1 = true ∨ t1 = true) (hc2 : s2 = true ∨ t2 = true) :
    (s2 = s1 ∧ t2 = t1) ∨
    (t2 = s1 ∧ s2 = t1) ∨
    (s2 = s1 ∧ xor s2 t2 = t1) ∨
    (xor s2 t2 = s1 ∧ s2 = t1) ∨
    (t2 = s1 ∧ xor s2 t2 = t1) ∨
    (xor s2 t2 = s1 ∧ t2 = t1) := by
  cases s1 <;> cases t1 <;> cases s2 <;> cases t2 <;> simp_all

lemma glue_cut3 {u v : E → V} (W : Finset V) (hcut : (cutSet u v W).card = 3)
    (h1 : HasFourFlow
      (fun e : {e : E // u e ∉ W ∨ v e ∉ W} => if h : u e.1 ∈ W then (none : Option {x : V // x ∉ W}) else some ⟨u e.1, h⟩)
      (fun e : {e : E // u e ∉ W ∨ v e ∉ W} => if h : v e.1 ∈ W then (none : Option {x : V // x ∉ W}) else some ⟨v e.1, h⟩))
    (h2 : HasFourFlow
      (fun e : {e : E // u e ∈ W ∨ v e ∈ W} => if h : u e.1 ∈ W then some ⟨u e.1, h⟩ else (none : Option {x : V // x ∈ W}))
      (fun e : {e : E // u e ∈ W ∨ v e ∈ W} => if h : v e.1 ∈ W then some ⟨v e.1, h⟩ else (none : Option {x : V // x ∈ W}))) :
    HasFourFlow u v := by
  let E1 := {e : E // u e ∉ W ∨ v e ∉ W}
  let E2 := {e : E // u e ∈ W ∨ v e ∈ W}
  let u1 : E1 → Option {x : V // x ∉ W} := fun e => if h : u e.1 ∈ W then none else some ⟨u e.1, h⟩
  let v1 : E1 → Option {x : V // x ∉ W} := fun e => if h : v e.1 ∈ W then none else some ⟨v e.1, h⟩
  let u2 : E2 → Option {x : V // x ∈ W} := fun e => if h : u e.1 ∈ W then some ⟨u e.1, h⟩ else none
  let v2 : E2 → Option {x : V // x ∈ W} := fun e => if h : v e.1 ∈ W then some ⟨v e.1, h⟩ else none
  obtain ⟨S1, T1, hS1, hT1, hcov1⟩ := h1
  obtain ⟨S2, T2, hS2, hT2, hcov2⟩ := h2
  obtain ⟨e1, e2, e3, h12, h13, h23, hcut_eq⟩ := Finset.card_eq_three.mp hcut
  have he_mem : ∀ e ∈ ({e1, e2, e3} : Finset E), (u e ∈ W) ≠ (v e ∈ W) := by
    intro e he
    rw [← hcut_eq] at he
    exact (mem_filter.mp he).2
  have he1 : u e1 ∉ W ∨ v e1 ∉ W := by have := he_mem e1 (by simp); tauto
  have he2 : u e2 ∉ W ∨ v e2 ∉ W := by have := he_mem e2 (by simp); tauto
  have he3 : u e3 ∉ W ∨ v e3 ∉ W := by have := he_mem e3 (by simp); tauto
  have hf1 : u e1 ∈ W ∨ v e1 ∈ W := by have := he_mem e1 (by simp); tauto
  have hf2 : u e2 ∈ W ∨ v e2 ∈ W := by have := he_mem e2 (by simp); tauto
  have hf3 : u e3 ∈ W ∨ v e3 ∈ W := by have := he_mem e3 (by simp); tauto
  let a1 : E1 := ⟨e1, he1⟩
  let a2 : E1 := ⟨e2, he2⟩
  let a3 : E1 := ⟨e3, he3⟩
  let b1 : E2 := ⟨e1, hf1⟩
  let b2 : E2 := ⟨e2, hf2⟩
  let b3 : E2 := ⟨e3, hf3⟩
  have inc_none1 : ∀ X : Finset E1, incCount u1 v1 X none =
      (if a1 ∈ X then 1 else 0) + (if a2 ∈ X then 1 else 0) + (if a3 ∈ X then 1 else 0) := by
    intro X
    have hdisj : Disjoint (X.filter fun e => u1 e = none) (X.filter fun e => v1 e = none) := by
      rw [Finset.disjoint_left]
      intro e hxu hxv
      simp only [mem_filter, u1, v1] at hxu hxv
      have huW : u e.1 ∈ W := by by_contra h; simp [h] at hxu
      have hvW : v e.1 ∈ W := by by_contra h; simp [h] at hxv
      exact e.2.elim (fun h => h huW) (fun h => h hvW)
    unfold incCount
    rw [← card_union_of_disjoint hdisj]
    have hset : (X.filter fun e => u1 e = none) ∪ (X.filter fun e => v1 e = none) =
        ({a1, a2, a3} : Finset E1).filter (· ∈ X) := by
      ext e
      simp only [mem_union, mem_filter, u1, v1, mem_insert, mem_singleton]
      constructor
      · rintro (⟨heX, h⟩ | ⟨heX, h⟩)
        · have huW : u e.1 ∈ W := by by_contra hc; simp [hc] at h
          have hvW : v e.1 ∉ W := e.2.resolve_left (not_not.mpr huW)
          have hcut_e : e.1 ∈ cutSet u v W := mem_filter.mpr ⟨mem_univ _, by simp [huW, hvW]⟩
          rw [hcut_eq] at hcut_e
          simp only [mem_insert, mem_singleton] at hcut_e
          refine ⟨?_, heX⟩
          rcases hcut_e with h | h | h
          · left; exact Subtype.ext h
          · right; left; exact Subtype.ext h
          · right; right; exact Subtype.ext h
        · have hvW : v e.1 ∈ W := by by_contra hc; simp [hc] at h
          have huW : u e.1 ∉ W := e.2.resolve_right (not_not.mpr hvW)
          have hcut_e : e.1 ∈ cutSet u v W := mem_filter.mpr ⟨mem_univ _, by simp [huW, hvW]⟩
          rw [hcut_eq] at hcut_e
          simp only [mem_insert, mem_singleton] at hcut_e
          refine ⟨?_, heX⟩
          rcases hcut_e with h | h | h
          · left; exact Subtype.ext h
          · right; left; exact Subtype.ext h
          · right; right; exact Subtype.ext h
      · rintro ⟨hmem, heX⟩
        have hdiff : (u e.1 ∈ W) ≠ (v e.1 ∈ W) := by
          rcases hmem with rfl | rfl | rfl
          · exact he_mem e1 (by simp)
          · exact he_mem e2 (by simp)
          · exact he_mem e3 (by simp)
        by_cases huW : u e.1 ∈ W
        · left; exact ⟨heX, by simp [huW]⟩
        · right
          have hvW : v e.1 ∈ W := by by_contra hv; exact hdiff (by simp [huW, hv])
          exact ⟨heX, by simp [hvW]⟩
    rw [hset]
    have ha12 : a1 ≠ a2 := fun h => h12 (congrArg Subtype.val h)
    have ha13 : a1 ≠ a3 := fun h => h13 (congrArg Subtype.val h)
    have ha23 : a2 ≠ a3 := fun h => h23 (congrArg Subtype.val h)
    exact card_filter_triple a1 a2 a3 ha12 ha13 ha23 X
  have inc_none2 : ∀ X : Finset E2, incCount u2 v2 X none =
      (if b1 ∈ X then 1 else 0) + (if b2 ∈ X then 1 else 0) + (if b3 ∈ X then 1 else 0) := by
    intro X
    have hdisj : Disjoint (X.filter fun e => u2 e = none) (X.filter fun e => v2 e = none) := by
      rw [Finset.disjoint_left]
      intro e hxu hxv
      simp only [mem_filter, u2, v2] at hxu hxv
      have huW : u e.1 ∉ W := by intro h; simp [h] at hxu
      have hvW : v e.1 ∉ W := by intro h; simp [h] at hxv
      exact e.2.elim huW hvW
    unfold incCount
    rw [← card_union_of_disjoint hdisj]
    have hset : (X.filter fun e => u2 e = none) ∪ (X.filter fun e => v2 e = none) =
        ({b1, b2, b3} : Finset E2).filter (· ∈ X) := by
      ext e
      simp only [mem_union, mem_filter, u2, v2, mem_insert, mem_singleton]
      constructor
      · rintro (⟨heX, h⟩ | ⟨heX, h⟩)
        · have huW : u e.1 ∉ W := by intro hc; simp [hc] at h
          have hvW : v e.1 ∈ W := e.2.resolve_left huW
          have hcut_e : e.1 ∈ cutSet u v W := mem_filter.mpr ⟨mem_univ _, by simp [huW, hvW]⟩
          rw [hcut_eq] at hcut_e
          simp only [mem_insert, mem_singleton] at hcut_e
          refine ⟨?_, heX⟩
          rcases hcut_e with h | h | h
          · left; exact Subtype.ext h
          · right; left; exact Subtype.ext h
          · right; right; exact Subtype.ext h
        · have hvW : v e.1 ∉ W := by intro hc; simp [hc] at h
          have huW : u e.1 ∈ W := e.2.resolve_right hvW
          have hcut_e : e.1 ∈ cutSet u v W := mem_filter.mpr ⟨mem_univ _, by simp [huW, hvW]⟩
          rw [hcut_eq] at hcut_e
          simp only [mem_insert, mem_singleton] at hcut_e
          refine ⟨?_, heX⟩
          rcases hcut_e with h | h | h
          · left; exact Subtype.ext h
          · right; left; exact Subtype.ext h
          · right; right; exact Subtype.ext h
      · rintro ⟨hmem, heX⟩
        have hdiff : (u e.1 ∈ W) ≠ (v e.1 ∈ W) := by
          rcases hmem with rfl | rfl | rfl
          · exact he_mem e1 (by simp)
          · exact he_mem e2 (by simp)
          · exact he_mem e3 (by simp)
        by_cases huW : u e.1 ∈ W
        · right
          have hvW : v e.1 ∉ W := by intro hv; exact hdiff (by simp [huW, hv])
          exact ⟨heX, by simp [hvW]⟩
        · left; exact ⟨heX, by simp [huW]⟩
    rw [hset]
    have hb12 : b1 ≠ b2 := fun h => h12 (congrArg Subtype.val h)
    have hb13 : b1 ≠ b3 := fun h => h13 (congrArg Subtype.val h)
    have hb23 : b2 ≠ b3 := fun h => h23 (congrArg Subtype.val h)
    exact card_filter_triple b1 b2 b3 hb12 hb13 hb23 X
  let U2 := symmDiff S2 T2
  have hU2 : IsEvenSet u2 v2 U2 := isEvenSet_symmDiff hS2 hT2
  have hS1n := hS1 none; rw [inc_none1] at hS1n
  have hT1n := hT1 none; rw [inc_none1] at hT1n
  have hS2n := hS2 none; rw [inc_none2] at hS2n
  have hT2n := hT2 none; rw [inc_none2] at hT2n
  have h1c1 : decide (a1 ∈ S1) = true ∨ decide (a1 ∈ T1) = true := by
    have h : a1 ∈ S1 ∨ a1 ∈ T1 := mem_union.mp (by rw [hcov1]; exact mem_univ a1)
    simpa using h
  have h1c2 : decide (a2 ∈ S1) = true ∨ decide (a2 ∈ T1) = true := by
    have h : a2 ∈ S1 ∨ a2 ∈ T1 := mem_union.mp (by rw [hcov1]; exact mem_univ a2)
    simpa using h
  have h1c3 : decide (a3 ∈ S1) = true ∨ decide (a3 ∈ T1) = true := by
    have h : a3 ∈ S1 ∨ a3 ∈ T1 := mem_union.mp (by rw [hcov1]; exact mem_univ a3)
    simpa using h
  have h2c1 : decide (b1 ∈ S2) = true ∨ decide (b1 ∈ T2) = true := by
    have h : b1 ∈ S2 ∨ b1 ∈ T2 := mem_union.mp (by rw [hcov2]; exact mem_univ b1)
    simpa using h
  have h2c2 : decide (b2 ∈ S2) = true ∨ decide (b2 ∈ T2) = true := by
    have h : b2 ∈ S2 ∨ b2 ∈ T2 := mem_union.mp (by rw [hcov2]; exact mem_univ b2)
    simpa using h
  have h2c3 : decide (b3 ∈ S2) = true ∨ decide (b3 ∈ T2) = true := by
    have h : b3 ∈ S2 ∨ b3 ∈ T2 := mem_union.mp (by rw [hcov2]; exact mem_univ b3)
    simpa using h
  have ⟨hS1_two, hT1_two⟩ := bool_triple_even_two
    (decide (a1 ∈ S1)) (decide (a2 ∈ S1)) (decide (a3 ∈ S1))
    (decide (a1 ∈ T1)) (decide (a2 ∈ T1)) (decide (a3 ∈ T1))
    (by simpa using hS1n) (by simpa using hT1n) h1c1 h1c2 h1c3
  have ⟨hS2_two, hT2_two⟩ := bool_triple_even_two
    (decide (b1 ∈ S2)) (decide (b2 ∈ S2)) (decide (b3 ∈ S2))
    (decide (b1 ∈ T2)) (decide (b2 ∈ T2)) (decide (b3 ∈ T2))
    (by simpa using hS2n) (by simpa using hT2n) h2c1 h2c2 h2c3
  have hex2 : ∀ (p1 p2 p3 : Bool),
      (if p1 then 1 else 0) + (if p2 then 1 else 0) + (if p3 then 1 else 0) = 2 →
      ∃ X2 : Finset E2, IsEvenSet u2 v2 X2 ∧ (X2 = S2 ∨ X2 = T2 ∨ X2 = U2) ∧
        (b1 ∈ X2 ↔ p1 = true) ∧ (b2 ∈ X2 ↔ p2 = true) ∧ (b3 ∈ X2 ↔ p3 = true) := by
    intro p1 p2 p3 hp
    rcases bool_triple_pick
      (decide (b1 ∈ S2)) (decide (b2 ∈ S2)) (decide (b3 ∈ S2))
      (decide (b1 ∈ T2)) (decide (b2 ∈ T2)) (decide (b3 ∈ T2))
      p1 p2 p3 hS2_two hT2_two h2c1 h2c2 h2c3 hp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · refine ⟨S2, hS2, Or.inl rfl, ?_, ?_, ?_⟩ <;> simp [← h1, ← h2, ← h3]
    · refine ⟨T2, hT2, Or.inr (Or.inl rfl), ?_, ?_, ?_⟩ <;> simp [← h1, ← h2, ← h3]
    · refine ⟨U2, hU2, Or.inr (Or.inr rfl), ?_, ?_, ?_⟩
      · rw [← h1]; simp only [U2, Finset.mem_symmDiff]; by_cases c : b1 ∈ S2 <;> by_cases d : b1 ∈ T2 <;> simp [c, d]
      · rw [← h2]; simp only [U2, Finset.mem_symmDiff]; by_cases c : b2 ∈ S2 <;> by_cases d : b2 ∈ T2 <;> simp [c, d]
      · rw [← h3]; simp only [U2, Finset.mem_symmDiff]; by_cases c : b3 ∈ S2 <;> by_cases d : b3 ∈ T2 <;> simp [c, d]
  obtain ⟨S2', hS2'e, hS2'm, hS2'1, hS2'2, hS2'3⟩ := hex2 (decide (a1 ∈ S1)) (decide (a2 ∈ S1)) (decide (a3 ∈ S1)) hS1_two
  obtain ⟨T2', hT2'e, hT2'm, hT2'1, hT2'2, hT2'3⟩ := hex2 (decide (a1 ∈ T1)) (decide (a2 ∈ T1)) (decide (a3 ∈ T1)) hT1_two
  have hS2'ne : S2' ≠ T2' := by
    intro heq
    have hc1 : decide (a1 ∈ S1) = decide (a1 ∈ T1) :=
      Bool.eq_iff_iff.mpr (hS2'1.symm.trans (by rw [heq]; exact hT2'1))
    have hc2 : decide (a2 ∈ S1) = decide (a2 ∈ T1) :=
      Bool.eq_iff_iff.mpr (hS2'2.symm.trans (by rw [heq]; exact hT2'2))
    have hc3 : decide (a3 ∈ S1) = decide (a3 ∈ T1) :=
      Bool.eq_iff_iff.mpr (hS2'3.symm.trans (by rw [heq]; exact hT2'3))
    rw [← hc1] at h1c1; rw [← hc2] at h1c2; rw [← hc3] at h1c3
    have d1 : decide (a1 ∈ S1) = true := h1c1.elim id id
    have d2 : decide (a2 ∈ S1) = true := h1c2.elim id id
    have d3 : decide (a3 ∈ S1) = true := h1c3.elim id id
    simp [d1, d2, d3] at hS1_two
  have hcov2' : S2' ∪ T2' = Finset.univ := by
    ext e
    simp only [mem_union, mem_univ, iff_true]
    have hst : e ∈ S2 ∨ e ∈ T2 := mem_union.mp (by rw [hcov2]; exact mem_univ e)
    rcases hS2'm with hS2' | hS2' | hS2' <;> rcases hT2'm with hT2' | hT2' | hT2'
    · exact (hS2'ne (hS2'.trans hT2'.symm)).elim
    · rw [hS2', hT2']; exact hst
    · rw [hS2', hT2']
      rcases hst with h | h
      · exact Or.inl h
      · by_cases hs : e ∈ S2
        · exact Or.inl hs
        · exact Or.inr (Finset.mem_symmDiff.mpr (Or.inr ⟨h, hs⟩))
    · rw [hS2', hT2']; exact hst.symm
    · exact (hS2'ne (hS2'.trans hT2'.symm)).elim
    · rw [hS2', hT2']
      rcases hst with h | h
      · by_cases ht : e ∈ T2
        · exact Or.inl ht
        · exact Or.inr (Finset.mem_symmDiff.mpr (Or.inl ⟨h, ht⟩))
      · exact Or.inl h
    · rw [hS2', hT2']
      rcases hst with h | h
      · exact Or.inr h
      · by_cases hs : e ∈ S2
        · exact Or.inr hs
        · exact Or.inl (Finset.mem_symmDiff.mpr (Or.inr ⟨h, hs⟩))
    · rw [hS2', hT2']
      rcases hst with h | h
      · by_cases ht : e ∈ T2
        · exact Or.inr ht
        · exact Or.inl (Finset.mem_symmDiff.mpr (Or.inl ⟨h, ht⟩))
      · exact Or.inr h
    · exact (hS2'ne (hS2'.trans hT2'.symm)).elim
  let glue (X1 : Finset E1) (X2 : Finset E2) : Finset E :=
    Finset.univ.filter fun e =>
      if h : u e ∉ W ∨ v e ∉ W then ⟨e, h⟩ ∈ X1
      else ⟨e, by by_contra hc; push Not at hc; exact h (Or.inl hc.1)⟩ ∈ X2
  have hagree : ∀ (X1 : Finset E1) (X2 : Finset E2),
      (b1 ∈ X2 ↔ a1 ∈ X1) → (b2 ∈ X2 ↔ a2 ∈ X1) → (b3 ∈ X2 ↔ a3 ∈ X1) →
      ∀ (e : E) (h1 : u e ∉ W ∨ v e ∉ W) (h2 : u e ∈ W ∨ v e ∈ W),
        (⟨e, h1⟩ ∈ X1 ↔ ⟨e, h2⟩ ∈ X2) := by
    intro X1 X2 g1 g2 g3 e h1 h2
    have hdiff : (u e ∈ W) ≠ (v e ∈ W) := by
      intro heq
      rcases h1 with h | h
      · exact h2.elim h (fun hv => h (heq.mpr hv))
      · exact h2.elim (fun hu => h (heq.mp hu)) h
    have hcut_e : e ∈ cutSet u v W := mem_filter.mpr ⟨mem_univ _, hdiff⟩
    rw [hcut_eq] at hcut_e
    simp only [mem_insert, mem_singleton] at hcut_e
    rcases hcut_e with rfl | rfl | rfl
    · exact g1.symm
    · exact g2.symm
    · exact g3.symm
  have hglue_even : ∀ (X1 : Finset E1) (X2 : Finset E2),
      IsEvenSet u1 v1 X1 → IsEvenSet u2 v2 X2 →
      (b1 ∈ X2 ↔ a1 ∈ X1) → (b2 ∈ X2 ↔ a2 ∈ X1) → (b3 ∈ X2 ↔ a3 ∈ X1) →
      IsEvenSet u v (glue X1 X2) := by
    intro X1 X2 hX1 hX2 g1 g2 g3 x
    by_cases hxW : x ∈ W
    · have hu_eq : ((glue X1 X2).filter fun e => u e = x).card =
          (X2.filter fun e => u2 e = some ⟨x, hxW⟩).card := by
        refine Finset.card_bij (fun e he => ⟨e, Or.inl (by rw [(mem_filter.mp he).2]; exact hxW)⟩) ?_ ?_ ?_
        · intro e he
          simp only [mem_filter, glue, mem_univ, true_and] at he ⊢
          rcases he with ⟨hg, hux⟩
          refine ⟨?_, by simp [u2, hux, hxW]⟩
          split_ifs at hg with h1
          · exact (hagree X1 X2 g1 g2 g3 e h1 _).mp hg
          · exact hg
        · intro a _ b _ hab; exact congrArg Subtype.val hab
        · intro e he
          simp only [mem_filter, u2] at he
          have hux : u e.1 = x := by
            by_cases huW : u e.1 ∈ W
            · simp only [huW, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at he; exact he.2
            · simp [huW] at he
          refine ⟨e.1, ?_, Subtype.ext rfl⟩
          simp only [mem_filter, glue, mem_univ, true_and]
          refine ⟨?_, hux⟩
          split_ifs with h1
          · exact (hagree X1 X2 g1 g2 g3 e.1 h1 e.2).mpr he.1
          · exact he.1
      have hv_eq : ((glue X1 X2).filter fun e => v e = x).card =
          (X2.filter fun e => v2 e = some ⟨x, hxW⟩).card := by
        refine Finset.card_bij (fun e he => ⟨e, Or.inr (by rw [(mem_filter.mp he).2]; exact hxW)⟩) ?_ ?_ ?_
        · intro e he
          simp only [mem_filter, glue, mem_univ, true_and] at he ⊢
          rcases he with ⟨hg, hvx⟩
          refine ⟨?_, by simp [v2, hvx, hxW]⟩
          split_ifs at hg with h1
          · exact (hagree X1 X2 g1 g2 g3 e h1 _).mp hg
          · exact hg
        · intro a _ b _ hab; exact congrArg Subtype.val hab
        · intro e he
          simp only [mem_filter, v2] at he
          have hvx : v e.1 = x := by
            by_cases hvW : v e.1 ∈ W
            · simp only [hvW, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at he; exact he.2
            · simp [hvW] at he
          refine ⟨e.1, ?_, Subtype.ext rfl⟩
          simp only [mem_filter, glue, mem_univ, true_and]
          refine ⟨?_, hvx⟩
          split_ifs with h1
          · exact (hagree X1 X2 g1 g2 g3 e.1 h1 e.2).mpr he.1
          · exact he.1
      unfold incCount; rw [hu_eq, hv_eq]; exact hX2 (some ⟨x, hxW⟩)
    · have hu_eq : ((glue X1 X2).filter fun e => u e = x).card =
          (X1.filter fun e => u1 e = some ⟨x, hxW⟩).card := by
        refine Finset.card_bij (fun e he => ⟨e, Or.inl (by rw [(mem_filter.mp he).2]; exact hxW)⟩) ?_ ?_ ?_
        · intro e he
          simp only [mem_filter, glue, mem_univ, true_and] at he ⊢
          rcases he with ⟨hg, hux⟩
          have h1 : u e ∉ W ∨ v e ∉ W := Or.inl (by rw [hux]; exact hxW)
          simp only [h1, ↓reduceDIte] at hg
          exact ⟨hg, by simp [u1, hux, hxW]⟩
        · intro a _ b _ hab; exact congrArg Subtype.val hab
        · intro e he
          simp only [mem_filter, u1] at he
          have hux : u e.1 = x := by
            by_cases huW : u e.1 ∈ W
            · simp [huW] at he
            · simp only [huW, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at he; exact he.2
          refine ⟨e.1, ?_, Subtype.ext rfl⟩
          simp only [mem_filter, glue, mem_univ, true_and, e.2, ↓reduceDIte]
          exact ⟨he.1, hux⟩
      have hv_eq : ((glue X1 X2).filter fun e => v e = x).card =
          (X1.filter fun e => v1 e = some ⟨x, hxW⟩).card := by
        refine Finset.card_bij (fun e he => ⟨e, Or.inr (by rw [(mem_filter.mp he).2]; exact hxW)⟩) ?_ ?_ ?_
        · intro e he
          simp only [mem_filter, glue, mem_univ, true_and] at he ⊢
          rcases he with ⟨hg, hvx⟩
          have h1 : u e ∉ W ∨ v e ∉ W := Or.inr (by rw [hvx]; exact hxW)
          simp only [h1, ↓reduceDIte] at hg
          exact ⟨hg, by simp [v1, hvx, hxW]⟩
        · intro a _ b _ hab; exact congrArg Subtype.val hab
        · intro e he
          simp only [mem_filter, v1] at he
          have hvx : v e.1 = x := by
            by_cases hvW : v e.1 ∈ W
            · simp [hvW] at he
            · simp only [hvW, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at he; exact he.2
          refine ⟨e.1, ?_, Subtype.ext rfl⟩
          simp only [mem_filter, glue, mem_univ, true_and, e.2, ↓reduceDIte]
          exact ⟨he.1, hvx⟩
      unfold incCount; rw [hu_eq, hv_eq]; exact hX1 (some ⟨x, hxW⟩)
  refine ⟨glue S1 S2', glue T1 T2', ?_, ?_, ?_⟩
  · exact hglue_even S1 S2' hS1 hS2'e (by simpa using hS2'1) (by simpa using hS2'2) (by simpa using hS2'3)
  · exact hglue_even T1 T2' hT1 hT2'e (by simpa using hT2'1) (by simpa using hT2'2) (by simpa using hT2'3)
  · ext e
    simp only [mem_union, mem_univ, iff_true, glue, mem_filter, true_and]
    split_ifs with h1
    · exact mem_union.mp (by rw [hcov1]; exact mem_univ (⟨e, h1⟩ : E1))
    · exact mem_union.mp (by rw [hcov2']; exact mem_univ (⟨e, by by_contra hc; push Not at hc; exact h1 (Or.inl hc.1)⟩ : E2))

lemma glue_cut2 {u v : E → V} (W : Finset V) (hcut : (cutSet u v W).card = 2)
    (h1 : HasFourFlow
      (fun e : {e : E // u e ∉ W ∨ v e ∉ W} => if h : u e.1 ∈ W then (none : Option {x : V // x ∉ W}) else some ⟨u e.1, h⟩)
      (fun e : {e : E // u e ∉ W ∨ v e ∉ W} => if h : v e.1 ∈ W then (none : Option {x : V // x ∉ W}) else some ⟨v e.1, h⟩))
    (h2 : HasFourFlow
      (fun e : {e : E // u e ∈ W ∨ v e ∈ W} => if h : u e.1 ∈ W then some ⟨u e.1, h⟩ else (none : Option {x : V // x ∈ W}))
      (fun e : {e : E // u e ∈ W ∨ v e ∈ W} => if h : v e.1 ∈ W then some ⟨v e.1, h⟩ else (none : Option {x : V // x ∈ W}))) :
    HasFourFlow u v := by
  let E1 := {e : E // u e ∉ W ∨ v e ∉ W}
  let E2 := {e : E // u e ∈ W ∨ v e ∈ W}
  let u1 : E1 → Option {x : V // x ∉ W} := fun e => if h : u e.1 ∈ W then none else some ⟨u e.1, h⟩
  let v1 : E1 → Option {x : V // x ∉ W} := fun e => if h : v e.1 ∈ W then none else some ⟨v e.1, h⟩
  let u2 : E2 → Option {x : V // x ∈ W} := fun e => if h : u e.1 ∈ W then some ⟨u e.1, h⟩ else none
  let v2 : E2 → Option {x : V // x ∈ W} := fun e => if h : v e.1 ∈ W then some ⟨v e.1, h⟩ else none
  obtain ⟨S1, T1, hS1, hT1, hcov1⟩ := h1
  obtain ⟨S2, T2, hS2, hT2, hcov2⟩ := h2
  obtain ⟨e1, e2, h12, hcut_eq⟩ := Finset.card_eq_two.mp hcut
  have he_mem : ∀ e ∈ ({e1, e2} : Finset E), (u e ∈ W) ≠ (v e ∈ W) := by
    intro e he
    rw [← hcut_eq] at he
    exact (mem_filter.mp he).2
  have he1 : u e1 ∉ W ∨ v e1 ∉ W := by have := he_mem e1 (by simp); tauto
  have he2 : u e2 ∉ W ∨ v e2 ∉ W := by have := he_mem e2 (by simp); tauto
  have hf1 : u e1 ∈ W ∨ v e1 ∈ W := by have := he_mem e1 (by simp); tauto
  have hf2 : u e2 ∈ W ∨ v e2 ∈ W := by have := he_mem e2 (by simp); tauto
  let a1 : E1 := ⟨e1, he1⟩
  let a2 : E1 := ⟨e2, he2⟩
  let b1 : E2 := ⟨e1, hf1⟩
  let b2 : E2 := ⟨e2, hf2⟩
  have inc_none1 : ∀ X : Finset E1, incCount u1 v1 X none =
      (if a1 ∈ X then 1 else 0) + (if a2 ∈ X then 1 else 0) := by
    intro X
    have hdisj : Disjoint (X.filter fun e => u1 e = none) (X.filter fun e => v1 e = none) := by
      rw [Finset.disjoint_left]
      intro e hxu hxv
      simp only [mem_filter, u1, v1] at hxu hxv
      have huW : u e.1 ∈ W := by by_contra h; simp [h] at hxu
      have hvW : v e.1 ∈ W := by by_contra h; simp [h] at hxv
      exact e.2.elim (fun h => h huW) (fun h => h hvW)
    unfold incCount
    rw [← card_union_of_disjoint hdisj]
    have hset : (X.filter fun e => u1 e = none) ∪ (X.filter fun e => v1 e = none) =
        ({a1, a2} : Finset E1).filter (· ∈ X) := by
      ext e
      simp only [mem_union, mem_filter, u1, v1, mem_insert, mem_singleton]
      constructor
      · rintro (⟨heX, h⟩ | ⟨heX, h⟩)
        · have huW : u e.1 ∈ W := by by_contra hc; simp [hc] at h
          have hvW : v e.1 ∉ W := e.2.resolve_left (not_not.mpr huW)
          have hcut_e : e.1 ∈ cutSet u v W := mem_filter.mpr ⟨mem_univ _, by simp [huW, hvW]⟩
          rw [hcut_eq] at hcut_e
          simp only [mem_insert, mem_singleton] at hcut_e
          exact ⟨hcut_e.imp Subtype.ext Subtype.ext, heX⟩
        · have hvW : v e.1 ∈ W := by by_contra hc; simp [hc] at h
          have huW : u e.1 ∉ W := e.2.resolve_right (not_not.mpr hvW)
          have hcut_e : e.1 ∈ cutSet u v W := mem_filter.mpr ⟨mem_univ _, by simp [huW, hvW]⟩
          rw [hcut_eq] at hcut_e
          simp only [mem_insert, mem_singleton] at hcut_e
          exact ⟨hcut_e.imp Subtype.ext Subtype.ext, heX⟩
      · rintro ⟨hmem, heX⟩
        have hdiff : (u e.1 ∈ W) ≠ (v e.1 ∈ W) := by
          rcases hmem with rfl | rfl
          · exact he_mem e1 (by simp)
          · exact he_mem e2 (by simp)
        by_cases huW : u e.1 ∈ W
        · left; exact ⟨heX, by simp [huW]⟩
        · right
          have hvW : v e.1 ∈ W := by by_contra hv; exact hdiff (by simp [huW, hv])
          exact ⟨heX, by simp [hvW]⟩
    rw [hset]
    have ha12 : a1 ≠ a2 := fun h => h12 (congrArg Subtype.val h)
    exact card_filter_pair a1 a2 ha12 X
  have inc_none2 : ∀ X : Finset E2, incCount u2 v2 X none =
      (if b1 ∈ X then 1 else 0) + (if b2 ∈ X then 1 else 0) := by
    intro X
    have hdisj : Disjoint (X.filter fun e => u2 e = none) (X.filter fun e => v2 e = none) := by
      rw [Finset.disjoint_left]
      intro e hxu hxv
      simp only [mem_filter, u2, v2] at hxu hxv
      have huW : u e.1 ∉ W := by intro h; simp [h] at hxu
      have hvW : v e.1 ∉ W := by intro h; simp [h] at hxv
      exact e.2.elim huW hvW
    unfold incCount
    rw [← card_union_of_disjoint hdisj]
    have hset : (X.filter fun e => u2 e = none) ∪ (X.filter fun e => v2 e = none) =
        ({b1, b2} : Finset E2).filter (· ∈ X) := by
      ext e
      simp only [mem_union, mem_filter, u2, v2, mem_insert, mem_singleton]
      constructor
      · rintro (⟨heX, h⟩ | ⟨heX, h⟩)
        · have huW : u e.1 ∉ W := by intro hc; simp [hc] at h
          have hvW : v e.1 ∈ W := e.2.resolve_left huW
          have hcut_e : e.1 ∈ cutSet u v W := mem_filter.mpr ⟨mem_univ _, by simp [huW, hvW]⟩
          rw [hcut_eq] at hcut_e
          simp only [mem_insert, mem_singleton] at hcut_e
          exact ⟨hcut_e.imp Subtype.ext Subtype.ext, heX⟩
        · have hvW : v e.1 ∉ W := by intro hc; simp [hc] at h
          have huW : u e.1 ∈ W := e.2.resolve_right hvW
          have hcut_e : e.1 ∈ cutSet u v W := mem_filter.mpr ⟨mem_univ _, by simp [huW, hvW]⟩
          rw [hcut_eq] at hcut_e
          simp only [mem_insert, mem_singleton] at hcut_e
          exact ⟨hcut_e.imp Subtype.ext Subtype.ext, heX⟩
      · rintro ⟨hmem, heX⟩
        have hdiff : (u e.1 ∈ W) ≠ (v e.1 ∈ W) := by
          rcases hmem with rfl | rfl
          · exact he_mem e1 (by simp)
          · exact he_mem e2 (by simp)
        by_cases huW : u e.1 ∈ W
        · right
          have hvW : v e.1 ∉ W := by intro hv; exact hdiff (by simp [huW, hv])
          exact ⟨heX, by simp [hvW]⟩
        · left; exact ⟨heX, by simp [huW]⟩
    rw [hset]
    have hb12 : b1 ≠ b2 := fun h => h12 (congrArg Subtype.val h)
    exact card_filter_pair b1 b2 hb12 X
  have hS1_eq : a1 ∈ S1 ↔ a2 ∈ S1 := by
    have h := hS1 none; rw [inc_none1] at h
    by_cases c1 : a1 ∈ S1 <;> by_cases c2 : a2 ∈ S1 <;> simp_all
  have hT1_eq : a1 ∈ T1 ↔ a2 ∈ T1 := by
    have h := hT1 none; rw [inc_none1] at h
    by_cases c1 : a1 ∈ T1 <;> by_cases c2 : a2 ∈ T1 <;> simp_all
  let U2 := symmDiff S2 T2
  have hU2 : IsEvenSet u2 v2 U2 := isEvenSet_symmDiff hS2 hT2
  have h1c1 : decide (a1 ∈ S1) = true ∨ decide (a1 ∈ T1) = true := by
    have h : a1 ∈ S1 ∨ a1 ∈ T1 := mem_union.mp (by rw [hcov1]; exact mem_univ a1)
    simpa using h
  have h2c1 : decide (b1 ∈ S2) = true ∨ decide (b1 ∈ T2) = true := by
    have h : b1 ∈ S2 ∨ b1 ∈ T2 := mem_union.mp (by rw [hcov2]; exact mem_univ b1)
    simpa using h
  have hex : ∃ S2' T2' : Finset E2, IsEvenSet u2 v2 S2' ∧ IsEvenSet u2 v2 T2' ∧
      S2' ∪ T2' = Finset.univ ∧ (b1 ∈ S2' ↔ a1 ∈ S1) ∧ (b1 ∈ T2' ↔ a1 ∈ T1) := by
    have hSU : S2 ∪ U2 = Finset.univ := by
      ext e; simp only [mem_union, mem_univ, iff_true, U2, Finset.mem_symmDiff]
      have hst : e ∈ S2 ∨ e ∈ T2 := mem_union.mp (by rw [hcov2]; exact mem_univ e)
      rcases hst with hs | ht
      · exact Or.inl hs
      · by_cases hs : e ∈ S2
        · exact Or.inl hs
        · exact Or.inr (Or.inr ⟨ht, hs⟩)
    have hTU : T2 ∪ U2 = Finset.univ := by
      ext e; simp only [mem_union, mem_univ, iff_true, U2, Finset.mem_symmDiff]
      have hst : e ∈ S2 ∨ e ∈ T2 := mem_union.mp (by rw [hcov2]; exact mem_univ e)
      rcases hst with hs | ht
      · by_cases ht : e ∈ T2
        · exact Or.inl ht
        · exact Or.inr (Or.inl ⟨hs, ht⟩)
      · exact Or.inl ht
    have hUS : U2 ∪ S2 = Finset.univ := by rw [union_comm]; exact hSU
    have hUT : U2 ∪ T2 = Finset.univ := by rw [union_comm]; exact hTU
    have hTS : T2 ∪ S2 = Finset.univ := by rw [union_comm]; exact hcov2
    have hUmem : b1 ∈ U2 ↔ xor (decide (b1 ∈ S2)) (decide (b1 ∈ T2)) = true := by
      simp only [U2, Finset.mem_symmDiff]; by_cases c : b1 ∈ S2 <;> by_cases d : b1 ∈ T2 <;> simp [c, d]
    rcases bool_pair_pick (decide (a1 ∈ S1)) (decide (a1 ∈ T1)) (decide (b1 ∈ S2)) (decide (b1 ∈ T2)) h1c1 h2c1 with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨S2, T2, hS2, hT2, hcov2, by simpa using congrArg (· = true) h1, by simpa using congrArg (· = true) h2⟩
    · exact ⟨T2, S2, hT2, hS2, hTS, by simpa using congrArg (· = true) h1, by simpa using congrArg (· = true) h2⟩
    · exact ⟨S2, U2, hS2, hU2, hSU, by simpa using congrArg (· = true) h1, hUmem.trans (by simpa using congrArg (· = true) h2)⟩
    · exact ⟨U2, S2, hU2, hS2, hUS, hUmem.trans (by simpa using congrArg (· = true) h1), by simpa using congrArg (· = true) h2⟩
    · exact ⟨T2, U2, hT2, hU2, hTU, by simpa using congrArg (· = true) h1, hUmem.trans (by simpa using congrArg (· = true) h2)⟩
    · exact ⟨U2, T2, hU2, hT2, hUT, hUmem.trans (by simpa using congrArg (· = true) h1), by simpa using congrArg (· = true) h2⟩
  obtain ⟨S2', T2', hS2'e, hT2'e, hcov2', hS2'1, hT2'1⟩ := hex
  have hS2'2 : b2 ∈ S2' ↔ a2 ∈ S1 := by
    have h := hS2'e none; rw [inc_none2] at h
    have h2' : b1 ∈ S2' ↔ b2 ∈ S2' := by
      by_cases c1 : b1 ∈ S2' <;> by_cases c2 : b2 ∈ S2' <;> simp_all
    exact h2'.symm.trans (hS2'1.trans hS1_eq)
  have hT2'2 : b2 ∈ T2' ↔ a2 ∈ T1 := by
    have h := hT2'e none; rw [inc_none2] at h
    have h2' : b1 ∈ T2' ↔ b2 ∈ T2' := by
      by_cases c1 : b1 ∈ T2' <;> by_cases c2 : b2 ∈ T2' <;> simp_all
    exact h2'.symm.trans (hT2'1.trans hT1_eq)
  let glue (X1 : Finset E1) (X2 : Finset E2) : Finset E :=
    Finset.univ.filter fun e =>
      if h : u e ∉ W ∨ v e ∉ W then ⟨e, h⟩ ∈ X1
      else ⟨e, by by_contra hc; push Not at hc; exact h (Or.inl hc.1)⟩ ∈ X2
  have hagree : ∀ (X1 : Finset E1) (X2 : Finset E2),
      (b1 ∈ X2 ↔ a1 ∈ X1) → (b2 ∈ X2 ↔ a2 ∈ X1) →
      ∀ (e : E) (h1 : u e ∉ W ∨ v e ∉ W) (h2 : u e ∈ W ∨ v e ∈ W),
        (⟨e, h1⟩ ∈ X1 ↔ ⟨e, h2⟩ ∈ X2) := by
    intro X1 X2 g1 g2 e h1 h2
    have hdiff : (u e ∈ W) ≠ (v e ∈ W) := by
      intro heq
      rcases h1 with h | h
      · exact h2.elim h (fun hv => h (heq.mpr hv))
      · exact h2.elim (fun hu => h (heq.mp hu)) h
    have hcut_e : e ∈ cutSet u v W := mem_filter.mpr ⟨mem_univ _, hdiff⟩
    rw [hcut_eq] at hcut_e
    simp only [mem_insert, mem_singleton] at hcut_e
    rcases hcut_e with rfl | rfl
    · exact g1.symm
    · exact g2.symm
  have hglue_even : ∀ (X1 : Finset E1) (X2 : Finset E2),
      IsEvenSet u1 v1 X1 → IsEvenSet u2 v2 X2 →
      (b1 ∈ X2 ↔ a1 ∈ X1) → (b2 ∈ X2 ↔ a2 ∈ X1) →
      IsEvenSet u v (glue X1 X2) := by
    intro X1 X2 hX1 hX2 g1 g2 x
    by_cases hxW : x ∈ W
    · have hu_eq : ((glue X1 X2).filter fun e => u e = x).card =
          (X2.filter fun e => u2 e = some ⟨x, hxW⟩).card := by
        refine Finset.card_bij (fun e he => ⟨e, Or.inl (by rw [(mem_filter.mp he).2]; exact hxW)⟩) ?_ ?_ ?_
        · intro e he
          simp only [mem_filter, glue, mem_univ, true_and] at he ⊢
          rcases he with ⟨hg, hux⟩
          refine ⟨?_, by simp [u2, hux, hxW]⟩
          split_ifs at hg with h1
          · exact (hagree X1 X2 g1 g2 e h1 _).mp hg
          · exact hg
        · intro a _ b _ hab; exact congrArg Subtype.val hab
        · intro e he
          simp only [mem_filter, u2] at he
          have hux : u e.1 = x := by
            by_cases huW : u e.1 ∈ W
            · simp only [huW, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at he; exact he.2
            · simp [huW] at he
          refine ⟨e.1, ?_, Subtype.ext rfl⟩
          simp only [mem_filter, glue, mem_univ, true_and]
          refine ⟨?_, hux⟩
          split_ifs with h1
          · exact (hagree X1 X2 g1 g2 e.1 h1 e.2).mpr he.1
          · exact he.1
      have hv_eq : ((glue X1 X2).filter fun e => v e = x).card =
          (X2.filter fun e => v2 e = some ⟨x, hxW⟩).card := by
        refine Finset.card_bij (fun e he => ⟨e, Or.inr (by rw [(mem_filter.mp he).2]; exact hxW)⟩) ?_ ?_ ?_
        · intro e he
          simp only [mem_filter, glue, mem_univ, true_and] at he ⊢
          rcases he with ⟨hg, hvx⟩
          refine ⟨?_, by simp [v2, hvx, hxW]⟩
          split_ifs at hg with h1
          · exact (hagree X1 X2 g1 g2 e h1 _).mp hg
          · exact hg
        · intro a _ b _ hab; exact congrArg Subtype.val hab
        · intro e he
          simp only [mem_filter, v2] at he
          have hvx : v e.1 = x := by
            by_cases hvW : v e.1 ∈ W
            · simp only [hvW, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at he; exact he.2
            · simp [hvW] at he
          refine ⟨e.1, ?_, Subtype.ext rfl⟩
          simp only [mem_filter, glue, mem_univ, true_and]
          refine ⟨?_, hvx⟩
          split_ifs with h1
          · exact (hagree X1 X2 g1 g2 e.1 h1 e.2).mpr he.1
          · exact he.1
      unfold incCount; rw [hu_eq, hv_eq]; exact hX2 (some ⟨x, hxW⟩)
    · have hu_eq : ((glue X1 X2).filter fun e => u e = x).card =
          (X1.filter fun e => u1 e = some ⟨x, hxW⟩).card := by
        refine Finset.card_bij (fun e he => ⟨e, Or.inl (by rw [(mem_filter.mp he).2]; exact hxW)⟩) ?_ ?_ ?_
        · intro e he
          simp only [mem_filter, glue, mem_univ, true_and] at he ⊢
          rcases he with ⟨hg, hux⟩
          have h1 : u e ∉ W ∨ v e ∉ W := Or.inl (by rw [hux]; exact hxW)
          simp only [h1, ↓reduceDIte] at hg
          exact ⟨hg, by simp [u1, hux, hxW]⟩
        · intro a _ b _ hab; exact congrArg Subtype.val hab
        · intro e he
          simp only [mem_filter, u1] at he
          have hux : u e.1 = x := by
            by_cases huW : u e.1 ∈ W
            · simp [huW] at he
            · simp only [huW, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at he; exact he.2
          refine ⟨e.1, ?_, Subtype.ext rfl⟩
          simp only [mem_filter, glue, mem_univ, true_and, e.2, ↓reduceDIte]
          exact ⟨he.1, hux⟩
      have hv_eq : ((glue X1 X2).filter fun e => v e = x).card =
          (X1.filter fun e => v1 e = some ⟨x, hxW⟩).card := by
        refine Finset.card_bij (fun e he => ⟨e, Or.inr (by rw [(mem_filter.mp he).2]; exact hxW)⟩) ?_ ?_ ?_
        · intro e he
          simp only [mem_filter, glue, mem_univ, true_and] at he ⊢
          rcases he with ⟨hg, hvx⟩
          have h1 : u e ∉ W ∨ v e ∉ W := Or.inr (by rw [hvx]; exact hxW)
          simp only [h1, ↓reduceDIte] at hg
          exact ⟨hg, by simp [v1, hvx, hxW]⟩
        · intro a _ b _ hab; exact congrArg Subtype.val hab
        · intro e he
          simp only [mem_filter, v1] at he
          have hvx : v e.1 = x := by
            by_cases hvW : v e.1 ∈ W
            · simp [hvW] at he
            · simp only [hvW, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at he; exact he.2
          refine ⟨e.1, ?_, Subtype.ext rfl⟩
          simp only [mem_filter, glue, mem_univ, true_and, e.2, ↓reduceDIte]
          exact ⟨he.1, hvx⟩
      unfold incCount; rw [hu_eq, hv_eq]; exact hX1 (some ⟨x, hxW⟩)
  refine ⟨glue S1 S2', glue T1 T2', ?_, ?_, ?_⟩
  · exact hglue_even S1 S2' hS1 hS2'e hS2'1 hS2'2
  · exact hglue_even T1 T2' hT1 hT2'e hT2'1 hT2'2
  · ext e
    simp only [mem_union, mem_univ, iff_true, glue, mem_filter, true_and]
    split_ifs with h1
    · exact mem_union.mp (by rw [hcov1]; exact mem_univ (⟨e, h1⟩ : E1))
    · exact mem_union.mp (by rw [hcov2']; exact mem_univ (⟨e, by by_contra hc; push Not at hc; exact h1 (Or.inl hc.1)⟩ : E2))

lemma contract_bridgeless {u v : E → V} (hB : Bridgeless u v) (W : Finset V) :
    Bridgeless
      (fun e : {e : E // u e ∉ W ∨ v e ∉ W} => if h : u e.1 ∈ W then (none : Option {x : V // x ∉ W}) else some ⟨u e.1, h⟩)
      (fun e : {e : E // u e ∉ W ∨ v e ∉ W} => if h : v e.1 ∈ W then (none : Option {x : V // x ∉ W}) else some ⟨v e.1, h⟩) := by
  let E1 := {e : E // u e ∉ W ∨ v e ∉ W}
  let u1 : E1 → Option {x : V // x ∉ W} := fun e => if h : u e.1 ∈ W then none else some ⟨u e.1, h⟩
  let v1 : E1 → Option {x : V // x ∉ W} := fun e => if h : v e.1 ∈ W then none else some ⟨v e.1, h⟩
  intro A1
  have hsym : ∀ B1 : Finset (Option {x : V // x ∉ W}), none ∉ B1 → (cutSet u1 v1 B1).card ≠ 1 := by
    intro B1 hnone
    let B : Finset V := Finset.univ.filter fun x => ∃ h : x ∉ W, some ⟨x, h⟩ ∈ B1
    have hcard : (cutSet u1 v1 B1).card = (cutSet u v B).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        simp only [cutSet, mem_filter, mem_univ, true_and] at he ⊢
        have hu : (u1 e ∈ B1) ↔ (u e.1 ∈ B) := by
          simp only [u1, B, mem_filter, mem_univ, true_and]
          split_ifs with h
          · simp [h, hnone]
          · simp [h]
        have hv : (v1 e ∈ B1) ↔ (v e.1 ∈ B) := by
          simp only [v1, B, mem_filter, mem_univ, true_and]
          split_ifs with h
          · simp [h, hnone]
          · simp [h]
        tauto
      · intro a _ b _ hab; exact Subtype.ext hab
      · intro e he
        simp only [cutSet, mem_filter, mem_univ, true_and] at he
        have he1 : u e ∉ W ∨ v e ∉ W := by
          by_contra hc; push Not at hc
          have huB : u e ∉ B := by simp [B, hc.1]
          have hvB : v e ∉ B := by simp [B, hc.2]
          exact he (by simp [huB, hvB])
        refine ⟨⟨e, he1⟩, ?_, rfl⟩
        simp only [cutSet, mem_filter, mem_univ, true_and]
        have hu : (u1 ⟨e, he1⟩ ∈ B1) ↔ (u e ∈ B) := by
          simp only [u1, B, mem_filter, mem_univ, true_and]
          split_ifs with h
          · simp [h, hnone]
          · simp [h]
        have hv : (v1 ⟨e, he1⟩ ∈ B1) ↔ (v e ∈ B) := by
          simp only [v1, B, mem_filter, mem_univ, true_and]
          split_ifs with h
          · simp [h, hnone]
          · simp [h]
        tauto
    rw [hcard]
    exact hB B
  by_cases h : none ∈ A1
  · rw [← cutSet_compl]
    exact hsym A1ᶜ (by simp [h])
  · exact hsym A1 h

lemma contract_bridgeless_in {u v : E → V} (hB : Bridgeless u v) (W : Finset V) :
    Bridgeless
      (fun e : {e : E // u e ∈ W ∨ v e ∈ W} => if h : u e.1 ∈ W then some ⟨u e.1, h⟩ else (none : Option {x : V // x ∈ W}))
      (fun e : {e : E // u e ∈ W ∨ v e ∈ W} => if h : v e.1 ∈ W then some ⟨v e.1, h⟩ else (none : Option {x : V // x ∈ W})) := by
  let E2 := {e : E // u e ∈ W ∨ v e ∈ W}
  let u2 : E2 → Option {x : V // x ∈ W} := fun e => if h : u e.1 ∈ W then some ⟨u e.1, h⟩ else none
  let v2 : E2 → Option {x : V // x ∈ W} := fun e => if h : v e.1 ∈ W then some ⟨v e.1, h⟩ else none
  intro A2
  have hsym : ∀ B2 : Finset (Option {x : V // x ∈ W}), none ∉ B2 → (cutSet u2 v2 B2).card ≠ 1 := by
    intro B2 hnone
    let B : Finset V := Finset.univ.filter fun x => ∃ h : x ∈ W, some ⟨x, h⟩ ∈ B2
    have hcard : (cutSet u2 v2 B2).card = (cutSet u v B).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        simp only [cutSet, mem_filter, mem_univ, true_and] at he ⊢
        have hu : (u2 e ∈ B2) ↔ (u e.1 ∈ B) := by
          simp only [u2, B, mem_filter, mem_univ, true_and]
          split_ifs with h
          · simp [h]
          · simp [h, hnone]
        have hv : (v2 e ∈ B2) ↔ (v e.1 ∈ B) := by
          simp only [v2, B, mem_filter, mem_univ, true_and]
          split_ifs with h
          · simp [h]
          · simp [h, hnone]
        tauto
      · intro a _ b _ hab; exact Subtype.ext hab
      · intro e he
        simp only [cutSet, mem_filter, mem_univ, true_and] at he
        have he2 : u e ∈ W ∨ v e ∈ W := by
          by_contra hc; push Not at hc
          have huB : u e ∉ B := by simp [B, hc.1]
          have hvB : v e ∉ B := by simp [B, hc.2]
          exact he (by simp [huB, hvB])
        refine ⟨⟨e, he2⟩, ?_, rfl⟩
        simp only [cutSet, mem_filter, mem_univ, true_and]
        have hu : (u2 ⟨e, he2⟩ ∈ B2) ↔ (u e ∈ B) := by
          simp only [u2, B, mem_filter, mem_univ, true_and]
          split_ifs with h
          · simp [h]
          · simp [h, hnone]
        have hv : (v2 ⟨e, he2⟩ ∈ B2) ↔ (v e ∈ B) := by
          simp only [v2, B, mem_filter, mem_univ, true_and]
          split_ifs with h
          · simp [h]
          · simp [h, hnone]
        tauto
    rw [hcard]
    exact hB B
  by_cases h : none ∈ A2
  · rw [← cutSet_compl]
    exact hsym A2ᶜ (by simp [h])
  · exact hsym A2 h

end Multigraph

section CubicBase

variable {V : Type} [Fintype V] [DecidableEq V]

def HasSimpleFourFlow (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
    (∀ x : V, Even (S.filter (x ∈ ·)).card) ∧
    (∀ x : V, Even (T.filter (x ∈ ·)).card) ∧
    S ∪ T = G.edgeFinset

lemma simpleFourFlow_of_three_matchings (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 M3 : Finset (Sym2 V))
    (h1 : M1 ⊆ G.edgeFinset) (h2 : M2 ⊆ G.edgeFinset) (h3 : M3 ⊆ G.edgeFinset)
    (hcov : M1 ∪ M2 ∪ M3 = G.edgeFinset)
    (hd12 : Disjoint M1 M2) (hd13 : Disjoint M1 M3)
    (hr1 : ∀ x : V, (M1.filter (x ∈ ·)).card = 1)
    (hr2 : ∀ x : V, (M2.filter (x ∈ ·)).card = 1)
    (hr3 : ∀ x : V, (M3.filter (x ∈ ·)).card = 1) :
    HasSimpleFourFlow G := by
  refine ⟨M1 ∪ M2, M1 ∪ M3, union_subset h1 h2, union_subset h1 h3, ?_, ?_, ?_⟩
  · intro x
    rw [filter_union, card_union_of_disjoint (hd12.mono (filter_subset _ _) (filter_subset _ _)),
      hr1 x, hr2 x]
    exact ⟨1, rfl⟩
  · intro x
    rw [filter_union, card_union_of_disjoint (hd13.mono (filter_subset _ _) (filter_subset _ _)),
      hr1 x, hr3 x]
    exact ⟨1, rfl⟩
  · rw [← hcov]
    ext e; simp only [mem_union]; tauto

lemma cubic_card4 (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 4)
    (hreg : ∀ x : V, G.degree x = 3) : HasSimpleFourFlow G := by
  let e : Fin 4 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  have hadj : ∀ i j : Fin 4, i ≠ j → G.Adj (e i) (e j) := by
    intro i j hij
    have hsub : G.neighborFinset (e i) ⊆ Finset.univ.erase (e i) := by
      intro w hw
      exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hw).ne', mem_univ _⟩
    have hceq : (G.neighborFinset (e i)).card = (Finset.univ.erase (e i)).card := by
      rw [G.card_neighborFinset_eq_degree, hreg (e i), card_erase_of_mem (mem_univ _), card_univ, hcard]
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hceq.symm)
    have hmem : e j ∈ Finset.univ.erase (e i) := mem_erase.mpr ⟨e.injective.ne hij.symm, mem_univ _⟩
    rw [← heq] at hmem
    exact (G.mem_neighborFinset _ _).mp hmem
  let M1 : Finset (Sym2 V) := {s(e 0, e 1), s(e 2, e 3)}
  let M2 : Finset (Sym2 V) := {s(e 0, e 2), s(e 1, e 3)}
  let M3 : Finset (Sym2 V) := {s(e 0, e 3), s(e 1, e 2)}
  apply simpleFourFlow_of_three_matchings G M1 M2 M3
  · intro x hx
    simp only [M1, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact G.mem_edgeFinset.mpr (hadj _ _ (by decide))
  · intro x hx
    simp only [M2, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact G.mem_edgeFinset.mpr (hadj _ _ (by decide))
  · intro x hx
    simp only [M3, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact G.mem_edgeFinset.mpr (hadj _ _ (by decide))
  · ext x
    induction x using Sym2.ind with
    | _ a b =>
      have ha : a = e (e.symm a) := (e.apply_symm_apply a).symm
      have hb : b = e (e.symm b) := (e.apply_symm_apply b).symm
      rw [ha, hb]
      generalize e.symm a = i, e.symm b = j
      simp only [M1, M2, M3, mem_union, mem_insert, mem_singleton, G.mem_edgeFinset, Sym2.eq_iff]
      fin_cases i <;> fin_cases j <;> simp [G.loopless, hadj, e.injective.eq_iff]
  · rw [Finset.disjoint_left]
    intro x hx hy
    simp only [M1, M2, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h <;>
      rw [Sym2.eq_iff] at h <;> simp [e.injective.eq_iff] at h
  · rw [Finset.disjoint_left]
    intro x hx hy
    simp only [M1, M3, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h <;>
      rw [Sym2.eq_iff] at h <;> simp [e.injective.eq_iff] at h
  · intro x
    rw [← e.apply_symm_apply x]; generalize e.symm x = i
    fin_cases i <;> simp [M1, filter_insert, filter_singleton, e.injective.eq_iff]
  · intro x
    rw [← e.apply_symm_apply x]; generalize e.symm x = i
    fin_cases i <;> simp [M2, filter_insert, filter_singleton, e.injective.eq_iff]
  · intro x
    rw [← e.apply_symm_apply x]; generalize e.symm x = i
    fin_cases i <;> simp [M3, filter_insert, filter_singleton, e.injective.eq_iff]

lemma cubic_card6_tf (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 6)
    (hreg : ∀ x : V, G.degree x = 3) (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c) :
    HasSimpleFourFlow G := by
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v0⟩ := hneV
  let B : Finset V := G.neighborFinset v0
  let A : Finset V := Bᶜ
  have hBcard : B.card = 3 := by rw [G.card_neighborFinset_eq_degree]; exact hreg v0
  have hAcard : A.card = 3 := by rw [card_compl, hcard, hBcard]
  have hBind : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := fun x hx y hy hxy =>
    htf x v0 y ((G.mem_neighborFinset _ _).mp hx).symm ((G.mem_neighborFinset _ _).mp hy) hxy
  have hBA : ∀ b ∈ B, ∀ a ∈ A, G.Adj b a := by
    intro b hb a ha
    have hsub : G.neighborFinset b ⊆ A := by
      intro w hw
      rw [mem_compl]
      intro hwB
      exact hBind b hb w hwB ((G.mem_neighborFinset _ _).mp hw)
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hreg, hAcard])
    rw [← heq] at ha
    exact (G.mem_neighborFinset _ _).mp ha
  have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have hsub : B ⊆ G.neighborFinset x := fun b hb =>
      (G.mem_neighborFinset _ _).mpr (hBA b hb x hx).symm
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hreg, hBcard])
    have hyB : y ∈ B := by rw [heq]; exact (G.mem_neighborFinset _ _).mpr hxy
    exact (mem_compl.mp hy) hyB
  let eA : Fin 3 ≃ {x : V // x ∈ A} := (Fintype.equivFinOfCardEq (by simp [hAcard])).symm
  let eB : Fin 3 ≃ {x : V // x ∈ B} := (Fintype.equivFinOfCardEq (by simp [hBcard])).symm
  let fA : Fin 3 → V := fun i => (eA i).1
  let fB : Fin 3 → V := fun i => (eB i).1
  have hdisjAB : ∀ i j : Fin 3, fA i ≠ fB j := by
    intro i j h
    exact (mem_compl.mp (eA i).2) (by change fA i ∈ B; rw [h]; exact (eB j).2)
  have hfAinj : Function.Injective fA := fun i j h => eA.injective (Subtype.ext h)
  have hfBinj : Function.Injective fB := fun i j h => eB.injective (Subtype.ext h)
  let M (k : Fin 3) : Finset (Sym2 V) := Finset.univ.image fun i : Fin 3 => s(fA i, fB (i + k))
  have hMk_sub : ∀ k : Fin 3, M k ⊆ G.edgeFinset := by
    intro k x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    exact G.mem_edgeFinset.mpr (hBA (fB (i + k)) (eB (i + k)).2 (fA i) (eA i).2).symm
  have hMk_disj : ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → Disjoint (M k₁) (M k₂) := by
    intro k₁ k₂ hk
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    obtain ⟨j, -, hj⟩ := mem_image.mp hy
    rcases Sym2.eq_iff.mp hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hij : j = i := hfAinj h1
      have hjk : j + k₂ = i + k₁ := hfBinj h2
      rw [hij] at hjk
      exact hk (add_left_cancel hjk).symm
    · exact hdisjAB j (i + k₁) h1
  have hMk_reg : ∀ (k : Fin 3) (x : V), ((M k).filter (x ∈ ·)).card = 1 := by
    intro k x
    by_cases hx : x ∈ A
    · let i := eA.symm ⟨x, hx⟩
      have hxi : fA i = x := by simp [fA, i]
      have hset : (M k).filter (x ∈ ·) = {s(fA i, fB (i + k))} := by
        ext e
        simp only [mem_filter, M, mem_image, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨⟨j, rfl⟩, hxj⟩
          rcases Sym2.mem_iff.mp hxj with rfl | rfl
          · rw [hfAinj hxi]
          · exact (hdisjAB i (j + k) hxi).elim
        · rintro rfl
          exact ⟨⟨i, rfl⟩, by rw [← hxi]; exact Sym2.mem_mk_left _ _⟩
      rw [hset, card_singleton]
    · have hxB : x ∈ B := by simpa [A, mem_compl] using hx
      let j := eB.symm ⟨x, hxB⟩
      have hxj : fB j = x := by simp [fB, j]
      let i := j - k
      have hset : (M k).filter (x ∈ ·) = {s(fA i, fB (i + k))} := by
        ext e
        simp only [mem_filter, M, mem_image, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨⟨l, rfl⟩, hxl⟩
          rcases Sym2.mem_iff.mp hxl with rfl | rfl
          · exact (hdisjAB l j hxj.symm).elim
          · have : l + k = j := hfBinj hxj.symm
            have hli : l = i := by simp [i, ← this]
            rw [hli]
        · rintro rfl
          exact ⟨⟨i, rfl⟩, by simp [i, hxj]⟩
      rw [hset, card_singleton]
  apply simpleFourFlow_of_three_matchings G (M 0) (M 1) (M 2)
    (hMk_sub 0) (hMk_sub 1) (hMk_sub 2) ?_
    (hMk_disj 0 1 (by decide)) (hMk_disj 0 2 (by decide))
    (hMk_reg 0) (hMk_reg 1) (hMk_reg 2)
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [mem_union, M, mem_image, mem_univ, true_and, G.mem_edgeFinset]
    constructor
    · rintro ((⟨i, h⟩ | ⟨i, h⟩) | ⟨i, h⟩) <;>
        rw [← h] <;> exact (hBA _ (eB _).2 _ (eA _).2).symm
    · intro hxy
      by_cases hxA : x ∈ A
      · have hyB : y ∈ B := by
          by_contra hyB
          exact hAind x hxA y (mem_compl.mpr hyB) hxy
        let i := eA.symm ⟨x, hxA⟩
        let j := eB.symm ⟨y, hyB⟩
        have hxi : fA i = x := by simp [fA, i]
        have hyj : fB j = y := by simp [fB, j]
        have hk : j = i + 0 ∨ j = i + 1 ∨ j = i + 2 :=
          (by decide : ∀ a b : Fin 3, b = a + 0 ∨ b = a + 1 ∨ b = a + 2) i j
        rcases hk with h | h | h
        · left; left; exact ⟨i, by rw [← h, hxi, hyj]⟩
        · left; right; exact ⟨i, by rw [← h, hxi, hyj]⟩
        · right; exact ⟨i, by rw [← h, hxi, hyj]⟩
      · have hxB : x ∈ B := by simpa [A, mem_compl] using hxA
        have hyA : y ∈ A := by
          rw [mem_compl]
          intro hyB
          exact hBind x hxB y hyB hxy
        let i := eA.symm ⟨y, hyA⟩
        let j := eB.symm ⟨x, hxB⟩
        have hyi : fA i = y := by simp [fA, i]
        have hxj : fB j = x := by simp [fB, j]
        have hk : j = i + 0 ∨ j = i + 1 ∨ j = i + 2 :=
          (by decide : ∀ a b : Fin 3, b = a + 0 ∨ b = a + 1 ∨ b = a + 2) i j
        rcases hk with h | h | h
        · left; left; exact ⟨i, by rw [← h, hyi, hxj, Sym2.eq_swap]⟩
        · left; right; exact ⟨i, by rw [← h, hyi, hxj, Sym2.eq_swap]⟩
        · right; exact ⟨i, by rw [← h, hyi, hxj, Sym2.eq_swap]⟩

lemma cubic_card8_tf (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 8)
    (hreg : ∀ x : V, G.degree x = 3) (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c) :
    HasSimpleFourFlow G := by
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v0⟩ := hneV
  let N : Finset V := G.neighborFinset v0
  have hNcard : N.card = 3 := by rw [G.card_neighborFinset_eq_degree]; exact hreg v0
  have hv0N : v0 ∉ N := fun h => G.loopless.irrefl v0 ((G.mem_neighborFinset _ _).mp h)
  let R : Finset V := (insert v0 N)ᶜ
  have hRcard : R.card = 4 := by
    rw [card_compl, card_insert_of_notMem hv0N, hNcard, hcard]
  have hNind : ∀ x ∈ N, ∀ y ∈ N, ¬ G.Adj x y := fun x hx y hy hxy =>
    htf x v0 y ((G.mem_neighborFinset _ _).mp hx).symm ((G.mem_neighborFinset _ _).mp hy) hxy
  have hRv0 : ∀ w ∈ R, ¬ G.Adj v0 w := fun w hw h =>
    (mem_compl.mp hw) (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr h))
  let degR (w : V) : ℕ := (R.filter (G.Adj w)).card
  let degN (w : V) : ℕ := (N.filter (G.Adj w)).card
  have hdeg_split : ∀ w ∈ R, degR w + degN w = 3 := by
    intro w hw
    have hdisj : Disjoint (R.filter (G.Adj w)) (N.filter (G.Adj w)) := by
      rw [Finset.disjoint_left]
      intro x hxR hxN
      exact (mem_compl.mp (mem_filter.mp hxR).1) (mem_insert_of_mem (mem_filter.mp hxN).1)
    have hunion : (R.filter (G.Adj w)) ∪ (N.filter (G.Adj w)) = G.neighborFinset w := by
      ext x
      simp only [mem_union, mem_filter, G.mem_neighborFinset]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro hwx
        by_cases hxN : x ∈ N
        · exact Or.inr ⟨hxN, hwx⟩
        · left
          refine ⟨mem_compl.mpr ?_, hwx⟩
          simp only [mem_insert, not_or]
          exact ⟨fun h => hRv0 w hw (h ▸ hwx.symm), hxN⟩
    rw [← card_union_of_disjoint hdisj, hunion, G.card_neighborFinset_eq_degree, hreg w]
  have hsumN : ∑ w ∈ R, degN w = 6 := by
    have h1 : ∑ w ∈ R, degN w = ∑ x ∈ N, (R.filter (G.Adj x)).card := by
      simp only [degN, card_eq_sum_ones, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun w _ => ?_
      simp [G.adj_comm]
    rw [h1]
    have hx2 : ∀ x ∈ N, (R.filter (G.Adj x)).card = 2 := by
      intro x hx
      have hsub : insert v0 (R.filter (G.Adj x)) = G.neighborFinset x := by
        ext y
        simp only [mem_insert, mem_filter, G.mem_neighborFinset]
        constructor
        · rintro (rfl | ⟨_, h⟩)
          · exact ((G.mem_neighborFinset _ _).mp hx).symm
          · exact h
        · intro hxy
          by_cases hy0 : y = v0
          · exact Or.inl hy0
          · right
            refine ⟨mem_compl.mpr ?_, hxy⟩
            simp only [mem_insert, not_or]
            exact ⟨hy0, fun hyN => hNind x hx y hyN hxy⟩
      have hv0R : v0 ∉ R.filter (G.Adj x) := fun h =>
        (mem_compl.mp (mem_filter.mp h).1) (mem_insert_self _ _)
      have hc := congrArg Finset.card hsub
      rw [card_insert_of_notMem hv0R, G.card_neighborFinset_eq_degree, hreg x] at hc
      omega
    rw [sum_congr rfl hx2, sum_const, hNcard]; rfl
  have hsumR : ∑ w ∈ R, degR w = 6 := by
    have htot : ∑ w ∈ R, (degR w + degN w) = 12 := by
      rw [sum_congr rfl hdeg_split, sum_const, hRcard]; rfl
    rw [sum_add_distrib, hsumN] at htot
    omega
  have hdegR_pos : ∀ w ∈ R, 1 ≤ degR w := by
    intro w hw
    by_contra h0
    have hw0 : degR w = 0 := by omega
    have hsum3 : ∑ z ∈ R.erase w, degR z = 6 := by
      rw [← sum_erase_add _ _ hw, hw0, add_zero] at hsumR
      exact hsumR
    have hcard3 : (R.erase w).card = 3 := by rw [card_erase_of_mem hw, hRcard]
    obtain ⟨x, y, z, hxy, hxz, hyz, hR3⟩ := Finset.card_eq_three.mp hcard3
    have hle2 : ∀ a ∈ R.erase w, degR a ≤ 2 := by
      intro a ha
      have hsub : R.filter (G.Adj a) ⊆ (R.erase w).erase a := by
        intro b hb
        obtain ⟨hbR, hab⟩ := mem_filter.mp hb
        refine mem_erase.mpr ⟨hab.ne', mem_erase.mpr ⟨?_, hbR⟩⟩
        intro hbw
        have : a ∈ R.filter (G.Adj w) := mem_filter.mpr ⟨mem_of_mem_erase ha, hbw ▸ hab.symm⟩
        have hpos : 0 < degR w := card_pos.mpr ⟨a, this⟩
        omega
      calc degR a ≤ ((R.erase w).erase a).card := card_le_card hsub
        _ = 2 := by rw [card_erase_of_mem ha, hcard3]
    have hx2 : degR x = 2 := by
      have hx := hle2 x (by rw [hR3]; simp)
      have hy := hle2 y (by rw [hR3]; simp)
      have hz := hle2 z (by rw [hR3]; simp)
      rw [hR3, sum_insert (by simp [hxy, hxz]), sum_pair hyz] at hsum3
      omega
    have hy2 : degR y = 2 := by
      have hx := hle2 x (by rw [hR3]; simp)
      have hy := hle2 y (by rw [hR3]; simp)
      have hz := hle2 z (by rw [hR3]; simp)
      rw [hR3, sum_insert (by simp [hxy, hxz]), sum_pair hyz] at hsum3
      omega
    have hadj3 : ∀ a ∈ ({x, y, z} : Finset V), degR a = 2 → ∀ b ∈ ({x, y, z} : Finset V), a ≠ b → G.Adj a b := by
      intro a ha hda b hb hab
      have hsub : R.filter (G.Adj a) ⊆ ({x, y, z} : Finset V).erase a := by
        intro c hc
        obtain ⟨hcR, hac⟩ := mem_filter.mp hc
        have hcw : c ≠ w := by
          intro hcw'
          have : a ∈ R.filter (G.Adj w) := mem_filter.mpr ⟨mem_of_mem_erase (hR3 ▸ ha), hcw' ▸ hac.symm⟩
          have hpos : 0 < degR w := card_pos.mpr ⟨a, this⟩
          omega
        exact mem_erase.mpr ⟨hac.ne', hR3 ▸ mem_erase.mpr ⟨hcw, hcR⟩⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by
        dsimp only [degR] at hda; rw [hda, card_erase_of_mem ha, ← hR3, hcard3])
      have hb' : b ∈ ({x, y, z} : Finset V).erase a := mem_erase.mpr ⟨hab.symm, hb⟩
      rw [← heq] at hb'
      exact (mem_filter.mp hb').2
    exact htf x y z (hadj3 x (by simp) hx2 y (by simp) hxy)
      (hadj3 y (by simp) hy2 z (by simp) hyz) (hadj3 x (by simp) hx2 z (by simp) hxz)
  by_cases hstar : ∃ w0 ∈ R, degR w0 = 3
  · obtain ⟨w0, hw0R, hw0deg⟩ := hstar
    have hRsub : R.filter (G.Adj w0) = R.erase w0 := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨hxR, hwx⟩ := mem_filter.mp hx
        exact mem_erase.mpr ⟨hwx.ne', hxR⟩
      · rw [card_erase_of_mem hw0R, hRcard]; exact le_of_eq hw0deg.symm
    let A : Finset V := insert v0 (R.erase w0)
    let B : Finset V := insert w0 N
    have hw0N : w0 ∉ N := fun h => (mem_compl.mp hw0R) (mem_insert_of_mem h)
    have hv0R : v0 ∉ R.erase w0 := fun h => (mem_compl.mp (mem_of_mem_erase h)) (mem_insert_self _ _)
    have hAcard : A.card = 4 := by rw [card_insert_of_notMem hv0R, card_erase_of_mem hw0R, hRcard]
    have hBcard : B.card = 4 := by rw [card_insert_of_notMem hw0N, hNcard]
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [A, B, mem_insert, mem_erase] at hxA hxB
      rcases hxA with rfl | ⟨hxw, hxR⟩
      · rcases hxB with rfl | h
        · exact (mem_compl.mp hw0R) (mem_insert_self _ _)
        · exact hv0N h
      · rcases hxB with rfl | h
        · exact hxw rfl
        · exact (mem_compl.mp hxR) (mem_insert_of_mem h)
    have hAB_univ : A ∪ B = Finset.univ := by
      refine Finset.eq_of_subset_of_card_le (subset_univ _) ?_
      rw [card_union_of_disjoint hAB_disj, hAcard, hBcard, card_univ, hcard]
    have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
      intro x hx y hy hxy
      simp only [A, mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact G.loopless.irrefl _ hxy
      · exact hRv0 y (mem_of_mem_erase hy) hxy
      · exact hRv0 x (mem_of_mem_erase hx) hxy.symm
      · have hwx : G.Adj w0 x := (mem_filter.mp (hRsub.symm ▸ hx)).2
        have hwy : G.Adj w0 y := (mem_filter.mp (hRsub.symm ▸ hy)).2
        exact htf x w0 y hwx.symm hwy hxy
    have hBind : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := by
      intro x hx y hy hxy
      simp only [B, mem_insert] at hx hy
      have hw0degN : degN w0 = 0 := by have := hdeg_split w0 hw0R; omega
      rcases hx with hx0 | hx <;> rcases hy with hy0 | hy
      · exact G.loopless.irrefl _ (hx0 ▸ hy0 ▸ hxy)
      · have : 0 < degN w0 := card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hx0 ▸ hxy⟩⟩
        omega
      · have : 0 < degN w0 := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hy0 ▸ hxy.symm⟩⟩
        omega
      · exact hNind x hx y hy hxy
    have hex_miss : ∀ a ∈ A, ∃! b ∈ B, ¬ G.Adj a b := by
      intro a ha
      have hsub : G.neighborFinset a ⊆ B := by
        intro y hy
        have hmem : y ∈ A ∪ B := by rw [hAB_univ]; exact mem_univ y
        rcases mem_union.mp hmem with hyA | hyB
        · exact (hAind a ha y hyA ((G.mem_neighborFinset _ _).mp hy)).elim
        · exact hyB
      have hdiff : (B \ G.neighborFinset a).card = 1 := by
        rw [card_sdiff_of_subset hsub, hBcard, G.card_neighborFinset_eq_degree, hreg a]
      obtain ⟨b, hb⟩ := card_eq_one.mp hdiff
      refine ⟨b, ?_, ?_⟩
      · have hbm : b ∈ B \ G.neighborFinset a := by rw [hb]; simp
        exact ⟨(mem_sdiff.mp hbm).1, fun h => (mem_sdiff.mp hbm).2 ((G.mem_neighborFinset _ _).mpr h)⟩
      · intro b' ⟨hb'B, hb'na⟩
        have hbm : b' ∈ B \ G.neighborFinset a :=
          mem_sdiff.mpr ⟨hb'B, fun h => hb'na ((G.mem_neighborFinset _ _).mp h)⟩
        rw [hb, mem_singleton] at hbm
        exact hbm
    let eA : Fin 4 ≃ {x : V // x ∈ A} := (Fintype.equivFinOfCardEq (by simp [hAcard])).symm
    let fA : Fin 4 → V := fun i => (eA i).1
    let fB : Fin 4 → V := fun i => Classical.choose (hex_miss (fA i) (eA i).2)
    have hfB_spec : ∀ i : Fin 4, fB i ∈ B ∧ ¬ G.Adj (fA i) (fB i) := fun i =>
      (Classical.choose_spec (hex_miss (fA i) (eA i).2)).1
    have hfA_inj : Function.Injective fA := fun i j h => eA.injective (Subtype.ext h)
    have hfB_inj : Function.Injective fB := by
      intro i j hij
      by_contra hne
      have hsub : G.neighborFinset (fB i) ⊆ (A.erase (fA i)).erase (fA j) := by
        intro x hx
        have hmem : x ∈ A ∪ B := by rw [hAB_univ]; exact mem_univ x
        have hxA : x ∈ A := by
          rcases mem_union.mp hmem with hxA | hxB
          · exact hxA
          · exact (hBind (fB i) (hfB_spec i).1 x hxB ((G.mem_neighborFinset _ _).mp hx)).elim
        refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hxA⟩⟩
        · rintro rfl; exact (hfB_spec j).2 (hij ▸ ((G.mem_neighborFinset _ _).mp hx).symm)
        · rintro rfl; exact (hfB_spec i).2 ((G.mem_neighborFinset _ _).mp hx).symm
      have hle := card_le_card hsub
      rw [G.card_neighborFinset_eq_degree, hreg,
        card_erase_of_mem (mem_erase.mpr ⟨hfA_inj.ne (Ne.symm hne), (eA j).2⟩),
        card_erase_of_mem (eA i).2, hAcard] at hle
      omega
    have hfB_surj : ∀ b ∈ B, ∃ i : Fin 4, fB i = b := by
      have himg : (Finset.univ.image fB) = B := by
        refine Finset.eq_of_subset_of_card_le (fun b hb => ?_) ?_
        · obtain ⟨i, -, rfl⟩ := mem_image.mp hb; exact (hfB_spec i).1
        · rw [card_image_of_injective _ hfB_inj, card_univ, Fintype.card_fin, hBcard]
      intro b hb
      rw [← himg] at hb
      obtain ⟨i, -, rfl⟩ := mem_image.mp hb
      exact ⟨i, rfl⟩
    have hadjAB : ∀ i j : Fin 4, G.Adj (fA i) (fB j) ↔ i ≠ j := by
      intro i j
      constructor
      · rintro h rfl; exact (hfB_spec i).2 h
      · intro hij
        by_contra hna
        have huniq := (Classical.choose_spec (hex_miss (fA i) (eA i).2)).2 (fB j) ⟨(hfB_spec j).1, hna⟩
        exact hij (hfB_inj huniq).symm
    have hdisj_f : ∀ i j : Fin 4, fA i ≠ fB j := fun i j h =>
      (Finset.disjoint_left.mp hAB_disj (eA i).2) (by change fA i ∈ B; rw [h]; exact (hfB_spec j).1)
    let p1 : Fin 4 → Fin 4 := ![1, 0, 3, 2]
    let p2 : Fin 4 → Fin 4 := ![2, 3, 0, 1]
    let p3 : Fin 4 → Fin 4 := ![3, 2, 1, 0]
    let M (p : Fin 4 → Fin 4) : Finset (Sym2 V) := Finset.univ.image fun i : Fin 4 => s(fA i, fB (p i))
    have hM_sub : ∀ p : Fin 4 → Fin 4, (∀ i, i ≠ p i) → M p ⊆ G.edgeFinset := by
      intro p hp e he
      obtain ⟨i, -, rfl⟩ := mem_image.mp he
      exact G.mem_edgeFinset.mpr ((hadjAB i (p i)).mpr (hp i))
    have hM_disj : ∀ p q : Fin 4 → Fin 4, (∀ i, p i ≠ q i) → Disjoint (M p) (M q) := by
      intro p q hpq
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨i, -, rfl⟩ := mem_image.mp he1
      obtain ⟨j, -, hj⟩ := mem_image.mp he2
      rcases Sym2.eq_iff.mp hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hij := hfA_inj h1
        have h2' := hfB_inj h2
        rw [hij] at h2'
        exact hpq i h2'.symm
      · exact hdisj_f j (p i) h1
    have hM_reg : ∀ p : Fin 4 → Fin 4, Function.Bijective p → ∀ x : V, ((M p).filter (x ∈ ·)).card = 1 := by
      intro p hp x
      have hmem : x ∈ A ∪ B := by rw [hAB_univ]; exact mem_univ x
      rcases mem_union.mp hmem with hxA | hxB
      · let i := eA.symm ⟨x, hxA⟩
        have hxi : fA i = x := by simp [fA, i]
        have hset : (M p).filter (x ∈ ·) = {s(fA i, fB (p i))} := by
          ext e
          simp only [mem_filter, M, mem_image, mem_univ, true_and, mem_singleton]
          constructor
          · rintro ⟨⟨j, rfl⟩, hxj⟩
            rcases Sym2.mem_iff.mp hxj with rfl | rfl
            · rw [hfA_inj hxi]
            · exact (hdisj_f i (p j) hxi).elim
          · rintro rfl
            exact ⟨⟨i, rfl⟩, by rw [← hxi]; exact Sym2.mem_mk_left _ _⟩
        rw [hset, card_singleton]
      · obtain ⟨j, hxj⟩ := hfB_surj x hxB
        obtain ⟨i, hpi⟩ := hp.2 j
        have hset : (M p).filter (x ∈ ·) = {s(fA i, fB (p i))} := by
          ext e
          simp only [mem_filter, M, mem_image, mem_univ, true_and, mem_singleton]
          constructor
          · rintro ⟨⟨l, rfl⟩, hxl⟩
            rcases Sym2.mem_iff.mp hxl with rfl | rfl
            · exact (hdisj_f l j hxj.symm).elim
            · have hpl : p l = j := hfB_inj hxj.symm
              rw [hp.1 (hpl.trans hpi.symm)]
          · rintro rfl
            exact ⟨⟨i, rfl⟩, by rw [hpi, hxj]; exact Sym2.mem_mk_right _ _⟩
        rw [hset, card_singleton]
    apply simpleFourFlow_of_three_matchings G (M p1) (M p2) (M p3)
      (hM_sub p1 (by decide)) (hM_sub p2 (by decide)) (hM_sub p3 (by decide)) ?_
      (hM_disj p1 p2 (by decide)) (hM_disj p1 p3 (by decide))
      (hM_reg p1 ⟨by decide, by decide⟩) (hM_reg p2 ⟨by decide, by decide⟩) (hM_reg p3 ⟨by decide, by decide⟩)
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_union, M, mem_image, mem_univ, true_and, G.mem_edgeFinset]
      constructor
      · rintro ((⟨i, h⟩ | ⟨i, h⟩) | ⟨i, h⟩) <;>
          rw [← h] <;> exact (hadjAB _ _).mpr (by fin_cases i <;> decide)
      · intro hxy
        have hxU : x ∈ A ∪ B := by rw [hAB_univ]; exact mem_univ x
        have hyU : y ∈ A ∪ B := by rw [hAB_univ]; exact mem_univ y
        rcases mem_union.mp hxU with hxA | hxB <;> rcases mem_union.mp hyU with hyA | hyB
        · exact (hAind x hxA y hyA hxy).elim
        · let i := eA.symm ⟨x, hxA⟩
          obtain ⟨j, hyj⟩ := hfB_surj y hyB
          have hxi : fA i = x := by simp [fA, i]
          have hij : i ≠ j := (hadjAB i j).mp (by rw [hxi, hyj]; exact hxy)
          have hcases : p1 i = j ∨ p2 i = j ∨ p3 i = j :=
            (by decide : ∀ a b : Fin 4, a ≠ b → p1 a = b ∨ p2 a = b ∨ p3 a = b) i j hij
          rcases hcases with h | h | h
          · left; left; exact ⟨i, by rw [h, hxi, hyj]⟩
          · left; right; exact ⟨i, by rw [h, hxi, hyj]⟩
          · right; exact ⟨i, by rw [h, hxi, hyj]⟩
        · obtain ⟨j, hxj⟩ := hfB_surj x hxB
          let i := eA.symm ⟨y, hyA⟩
          have hyi : fA i = y := by simp [fA, i]
          have hij : i ≠ j := (hadjAB i j).mp (by rw [hyi, hxj]; exact hxy.symm)
          have hcases : p1 i = j ∨ p2 i = j ∨ p3 i = j :=
            (by decide : ∀ a b : Fin 4, a ≠ b → p1 a = b ∨ p2 a = b ∨ p3 a = b) i j hij
          rcases hcases with h | h | h
          · left; left; exact ⟨i, by rw [h, hyi, hxj, Sym2.eq_swap]⟩
          · left; right; exact ⟨i, by rw [h, hyi, hxj, Sym2.eq_swap]⟩
          · right; exact ⟨i, by rw [h, hyi, hxj, Sym2.eq_swap]⟩
        · exact (hBind x hxB y hyB hxy).elim
  · have hdegR_le2 : ∀ w ∈ R, degR w ≤ 2 := by
      intro w hw
      have hle3 : degR w ≤ 3 := by have := hdeg_split w hw; omega
      have hne3 : degR w ≠ 3 := fun h => hstar ⟨w, hw, h⟩
      omega
    let R2 := R.filter fun w => degR w = 2
    let R1 := R.filter fun w => degR w = 1
    have hRpart : R = R2 ∪ R1 := by
      ext w
      simp only [R2, R1, mem_union, mem_filter]
      constructor
      · intro hw
        have h1 := hdegR_pos w hw; have h2 := hdegR_le2 w hw
        rcases (show degR w = 2 ∨ degR w = 1 by omega) with h | h
        · exact Or.inl ⟨hw, h⟩
        · exact Or.inr ⟨hw, h⟩
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    have hRdisj : Disjoint R2 R1 := by
      rw [Finset.disjoint_left]; intro w h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hR2card : R2.card = 2 := by
      have hsum : ∑ w ∈ R, degR w = 2 * R2.card + R1.card := by
        rw [hRpart, sum_union hRdisj]
        have s2 : ∑ w ∈ R2, degR w = 2 * R2.card := by
          rw [sum_congr rfl (fun w hw => (mem_filter.mp hw).2), sum_const]; ring
        have s1 : ∑ w ∈ R1, degR w = R1.card := by
          rw [sum_congr rfl (fun w hw => (mem_filter.mp hw).2), sum_const]; ring
        rw [s2, s1]
      have hc : R2.card + R1.card = 4 := by
        rw [← card_union_of_disjoint hRdisj, ← hRpart, hRcard]
      omega
    have hR1card : R1.card = 2 := by
      have hc : R2.card + R1.card = 4 := by
        rw [← card_union_of_disjoint hRdisj, ← hRpart, hRcard]
      omega
    obtain ⟨w1, w2, hw12, hR2eq⟩ := card_eq_two.mp hR2card
    obtain ⟨w0, w3, hw03, hR1eq⟩ := card_eq_two.mp hR1card
    have hw1m : w1 ∈ R2 := by rw [hR2eq]; simp
    have hw2m : w2 ∈ R2 := by rw [hR2eq]; simp
    have hw0m : w0 ∈ R1 := by rw [hR1eq]; simp
    have hw3m : w3 ∈ R1 := by rw [hR1eq]; simp
    have hw1R : w1 ∈ R := (mem_filter.mp hw1m).1
    have hw2R : w2 ∈ R := (mem_filter.mp hw2m).1
    have hw0R : w0 ∈ R := (mem_filter.mp hw0m).1
    have hw3R : w3 ∈ R := (mem_filter.mp hw3m).1
    have hw1d : degR w1 = 2 := (mem_filter.mp hw1m).2
    have hw2d : degR w2 = 2 := (mem_filter.mp hw2m).2
    have hw0d : degR w0 = 1 := (mem_filter.mp hw0m).2
    have hw3d : degR w3 = 1 := (mem_filter.mp hw3m).2
    have hReq : R = {w1, w2, w0, w3} := by
      rw [hRpart, hR2eq, hR1eq]; ext x; simp; tauto
    have hw10 : w1 ≠ w0 := fun h => Finset.disjoint_left.mp hRdisj hw1m (h ▸ hw0m)
    have hw13 : w1 ≠ w3 := fun h => Finset.disjoint_left.mp hRdisj hw1m (h ▸ hw3m)
    have hw20 : w2 ≠ w0 := fun h => Finset.disjoint_left.mp hRdisj hw2m (h ▸ hw0m)
    have hw23 : w2 ≠ w3 := fun h => Finset.disjoint_left.mp hRdisj hw2m (h ▸ hw3m)
    have hw12_adj : G.Adj w1 w2 := by
      by_contra hna
      have h1sub : R.filter (G.Adj w1) ⊆ {w0, w3} := by
        intro x hx; obtain ⟨hxR, hx1⟩ := mem_filter.mp hx
        rw [hReq] at hxR; simp only [mem_insert, mem_singleton] at hxR ⊢
        rcases hxR with rfl | rfl | rfl | rfl
        · exact (G.loopless.irrefl _ hx1).elim
        · exact (hna hx1).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      have h2sub : R.filter (G.Adj w2) ⊆ {w0, w3} := by
        intro x hx; obtain ⟨hxR, hx2⟩ := mem_filter.mp hx
        rw [hReq] at hxR; simp only [mem_insert, mem_singleton] at hxR ⊢
        rcases hxR with rfl | rfl | rfl | rfl
        · exact (hna hx2.symm).elim
        · exact (G.loopless.irrefl _ hx2).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      have h1eq := Finset.eq_of_subset_of_card_le h1sub (by rw [card_pair hw03]; exact le_of_eq hw1d.symm)
      have h2eq := Finset.eq_of_subset_of_card_le h2sub (by rw [card_pair hw03]; exact le_of_eq hw2d.symm)
      have hw0_1 : G.Adj w0 w1 := ((mem_filter.mp (h1eq.symm ▸ mem_insert_self w0 {w3})).2).symm
      have hw0_2 : G.Adj w0 w2 := ((mem_filter.mp (h2eq.symm ▸ mem_insert_self w0 {w3})).2).symm
      have hsub0 : {w1, w2} ⊆ R.filter (G.Adj w0) := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_filter.mpr ⟨hw1R, hw0_1⟩
        · exact mem_filter.mpr ⟨hw2R, hw0_2⟩
      have hc := card_le_card hsub0
      change ({w1, w2} : Finset V).card ≤ degR w0 at hc
      rw [card_pair hw12] at hc; exact absurd hc (by omega)
    have hw1_other : G.Adj w1 w0 ∨ G.Adj w1 w3 := by
      by_contra h
      push Not at h
      have hsub : R.filter (G.Adj w1) ⊆ {w2} := by
        intro x hx; obtain ⟨hxR, hx1⟩ := mem_filter.mp hx
        rw [hReq] at hxR; simp only [mem_insert, mem_singleton] at hxR ⊢
        rcases hxR with rfl | rfl | rfl | rfl
        · exact (G.loopless.irrefl _ hx1).elim
        · rfl
        · exact (h.1 hx1).elim
        · exact (h.2 hx1).elim
      have hc := card_le_card hsub
      change degR w1 ≤ ({w2} : Finset V).card at hc
      rw [card_singleton] at hc; exact absurd hc (by omega)
    obtain ⟨u0, u3, hu03, hu_set, hu0R, hu3R, hu0d, hu3d, hw1_u0⟩ :
        ∃ u0 u3 : V, u0 ≠ u3 ∧ ({u0, u3} : Finset V) = {w0, w3} ∧
          u0 ∈ R ∧ u3 ∈ R ∧ degR u0 = 1 ∧ degR u3 = 1 ∧ G.Adj w1 u0 := by
      rcases hw1_other with h | h
      · exact ⟨w0, w3, hw03, rfl, hw0R, hw3R, hw0d, hw3d, h⟩
      · exact ⟨w3, w0, hw03.symm, by rw [pair_comm], hw3R, hw0R, hw3d, hw0d, h⟩
    have hReq' : R = {w1, w2, u0, u3} := by
      rw [hReq]; ext x; have := Finset.ext_iff.mp hu_set x; simp_all
    have hw1_u0_ne : w1 ≠ u0 := hw1_u0.ne
    have hw1_u3_ne : w1 ≠ u3 := fun h => by
      have : u3 ∈ ({w0, w3} : Finset V) := hu_set ▸ by simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with h' | h' <;> [exact hw10 (h.trans h'); exact hw13 (h.trans h')]
    have hw2_u0_ne : w2 ≠ u0 := fun h => by
      have : u0 ∈ ({w0, w3} : Finset V) := hu_set ▸ by simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with h' | h' <;> [exact hw20 (h.trans h'); exact hw23 (h.trans h')]
    have hw2_u3_ne : w2 ≠ u3 := fun h => by
      have : u3 ∈ ({w0, w3} : Finset V) := hu_set ▸ by simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with h' | h' <;> [exact hw20 (h.trans h'); exact hw23 (h.trans h')]
    have hu0_only : R.filter (G.Adj u0) = {w1} := by
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_singleton]; exact le_of_eq hu0d.symm)
      intro x hx; simp only [mem_singleton]; by_contra hne
      have hsub : {w1, x} ⊆ R.filter (G.Adj u0) := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact mem_filter.mpr ⟨hw1R, hw1_u0.symm⟩
        · exact hx
      have hc := card_le_card hsub; change ({w1, x} : Finset V).card ≤ degR u0 at hc
      rw [card_pair (Ne.symm hne)] at hc; omega
    have hu0_nw2 : ¬ G.Adj u0 w2 := fun h => by
      have : w2 ∈ R.filter (G.Adj u0) := mem_filter.mpr ⟨hw2R, h⟩
      rw [hu0_only, mem_singleton] at this; exact hw12 this.symm
    have hw2_u3 : G.Adj w2 u3 := by
      by_contra hna
      have hsub : R.filter (G.Adj w2) ⊆ {w1} := by
        intro x hx; obtain ⟨hxR, hx2⟩ := mem_filter.mp hx
        rw [hReq'] at hxR; simp only [mem_insert, mem_singleton] at hxR ⊢
        rcases hxR with rfl | rfl | rfl | rfl
        · rfl
        · exact (G.loopless.irrefl _ hx2).elim
        · exact (hu0_nw2 hx2.symm).elim
        · exact (hna hx2).elim
      have hc := card_le_card hsub; change degR w2 ≤ ({w1} : Finset V).card at hc
      rw [card_singleton] at hc; exact absurd hc (by omega)
    have hnw1 : degN w1 = 1 := by have := hdeg_split w1 hw1R; omega
    have hnw2 : degN w2 = 1 := by have := hdeg_split w2 hw2R; omega
    have hnu0 : degN u0 = 2 := by have := hdeg_split u0 hu0R; omega
    have hnu3 : degN u3 = 2 := by have := hdeg_split u3 hu3R; omega
    obtain ⟨c, hc_eq⟩ := card_eq_one.mp hnw1
    obtain ⟨b, hb_eq⟩ := card_eq_one.mp hnw2
    have hcN : c ∈ N := (mem_filter.mp (hc_eq.symm ▸ mem_singleton_self c)).1
    have hw1c : G.Adj w1 c := (mem_filter.mp (hc_eq.symm ▸ mem_singleton_self c)).2
    have hbN : b ∈ N := (mem_filter.mp (hb_eq.symm ▸ mem_singleton_self b)).1
    have hw2b : G.Adj w2 b := (mem_filter.mp (hb_eq.symm ▸ mem_singleton_self b)).2
    have hbc : b ≠ c := by
      rintro rfl
      exact htf w1 w2 b hw12_adj hw2b hw1c
    have hNerase : ((N.erase b).erase c).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hbc.symm, hcN⟩), card_erase_of_mem hbN, hNcard]
    obtain ⟨a, ha_eq⟩ := card_eq_one.mp hNerase
    have haN : a ∈ N := mem_of_mem_erase (mem_of_mem_erase (ha_eq.symm ▸ mem_singleton_self a))
    have hab : a ≠ b := (mem_erase.mp (mem_of_mem_erase (ha_eq.symm ▸ mem_singleton_self a))).1
    have hac : a ≠ c := (mem_erase.mp (ha_eq.symm ▸ mem_singleton_self a)).1
    have hNeq : N = {a, b, c} := by
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc, hNcard])
      intro x hx
      by_cases hxb : x = b
      · simp [hxb]
      · by_cases hxc : x = c
        · simp [hxc]
        · have hx' : x ∈ (N.erase b).erase c := mem_erase.mpr ⟨hxc, mem_erase.mpr ⟨hxb, hx⟩⟩
          rw [ha_eq, mem_singleton] at hx'; simp [hx']
    have hu0_nc : ¬ G.Adj u0 c := fun h => htf u0 w1 c hw1_u0.symm hw1c h
    have hu0_N : N.filter (G.Adj u0) = {a, b} := by
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_pair hab]; exact le_of_eq hnu0.symm)
      intro x hx; obtain ⟨hxN, hx0⟩ := mem_filter.mp hx
      rw [hNeq] at hxN; simp only [mem_insert, mem_singleton] at hxN ⊢
      rcases hxN with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hu0_nc hx0).elim
    have hu0a : G.Adj u0 a := (mem_filter.mp (hu0_N.symm ▸ mem_insert_self a {b})).2
    have hu0b : G.Adj u0 b := (mem_filter.mp (hu0_N.symm ▸ mem_insert_of_mem (mem_singleton_self b))).2
    have hu3_nb : ¬ G.Adj u3 b := fun h => htf u3 w2 b hw2_u3.symm hw2b h
    have hu3_N : N.filter (G.Adj u3) = {a, c} := by
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_pair hac]; exact le_of_eq hnu3.symm)
      intro x hx; obtain ⟨hxN, hx3⟩ := mem_filter.mp hx
      rw [hNeq] at hxN; simp only [mem_insert, mem_singleton] at hxN ⊢
      rcases hxN with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hu3_nb hx3).elim
      · exact Or.inr rfl
    have hu3a : G.Adj u3 a := (mem_filter.mp (hu3_N.symm ▸ mem_insert_self a {c})).2
    have hu3c : G.Adj u3 c := (mem_filter.mp (hu3_N.symm ▸ mem_insert_of_mem (mem_singleton_self c))).2
    have hv0a : G.Adj v0 a := (G.mem_neighborFinset _ _).mp haN
    have hv0b : G.Adj v0 b := (G.mem_neighborFinset _ _).mp hbN
    have hv0c : G.Adj v0 c := (G.mem_neighborFinset _ _).mp hcN
    let f : Fin 8 → V := ![v0, a, b, c, u0, w1, w2, u3]
    have hfinj : Function.Injective f := by
      have hdisj_v0 : ∀ x ∈ N, v0 ≠ x := fun x hx h => hv0N (h ▸ hx)
      have hdisj_R_N : ∀ w ∈ R, ∀ x ∈ N, w ≠ x := fun w hw x hx h =>
        (mem_compl.mp hw) (mem_insert_of_mem (h ▸ hx))
      have hdisj_R_v0 : ∀ w ∈ R, w ≠ v0 := fun w hw h =>
        (mem_compl.mp hw) (h ▸ mem_insert_self v0 N)
      let L : List V := [v0, a, b, c, u0, w1, w2, u3]
      have hnd : L.Nodup := by
        simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hdisj_v0 a haN, hdisj_v0 b hbN, hdisj_v0 c hcN, (hdisj_R_v0 u0 hu0R).symm,
            (hdisj_R_v0 w1 hw1R).symm, (hdisj_R_v0 w2 hw2R).symm, (hdisj_R_v0 u3 hu3R).symm⟩,
          ⟨hab, hac, (hdisj_R_N u0 hu0R a haN).symm, (hdisj_R_N w1 hw1R a haN).symm,
            (hdisj_R_N w2 hw2R a haN).symm, (hdisj_R_N u3 hu3R a haN).symm⟩,
          ⟨hbc, (hdisj_R_N u0 hu0R b hbN).symm, (hdisj_R_N w1 hw1R b hbN).symm,
            (hdisj_R_N w2 hw2R b hbN).symm, (hdisj_R_N u3 hu3R b hbN).symm⟩,
          ⟨(hdisj_R_N u0 hu0R c hcN).symm, (hdisj_R_N w1 hw1R c hcN).symm,
            (hdisj_R_N w2 hw2R c hcN).symm, (hdisj_R_N u3 hu3R c hcN).symm⟩,
          ⟨hw1_u0_ne.symm, hw2_u0_ne.symm, hu03⟩,
          ⟨hw12, hw1_u3_ne⟩,
          hw2_u3_ne⟩
      have hfget : ∀ i : Fin 8, f i = L.get (i.cast rfl) := by
        intro i; fin_cases i <;> rfl
      intro i j hij
      have hget : L.get (i.cast rfl) = L.get (j.cast rfl) := by rw [← hfget i, ← hfget j]; exact hij
      have := List.nodup_iff_injective_get.mp hnd hget
      exact Fin.ext (congrArg Fin.val this)
    let e : Fin 8 ≃ V := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp [hcard]⟩)
    let M1 : Finset (Sym2 V) := {s(e 0, e 1), s(e 4, e 2), s(e 5, e 6), s(e 7, e 3)}
    let M2 : Finset (Sym2 V) := {s(e 0, e 2), s(e 4, e 1), s(e 5, e 3), s(e 6, e 7)}
    let M3 : Finset (Sym2 V) := {s(e 0, e 3), s(e 4, e 5), s(e 6, e 2), s(e 7, e 1)}
    have hM1s : M1 ⊆ G.edgeFinset := by
      intro x hx; simp only [M1, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact G.mem_edgeFinset.mpr hv0a
      · exact G.mem_edgeFinset.mpr hu0b
      · exact G.mem_edgeFinset.mpr hw12_adj
      · exact G.mem_edgeFinset.mpr hu3c
    have hM2s : M2 ⊆ G.edgeFinset := by
      intro x hx; simp only [M2, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact G.mem_edgeFinset.mpr hv0b
      · exact G.mem_edgeFinset.mpr hu0a
      · exact G.mem_edgeFinset.mpr hw1c
      · exact G.mem_edgeFinset.mpr hw2_u3
    have hM3s : M3 ⊆ G.edgeFinset := by
      intro x hx; simp only [M3, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact G.mem_edgeFinset.mpr hv0c
      · exact G.mem_edgeFinset.mpr hw1_u0.symm
      · exact G.mem_edgeFinset.mpr hw2b
      · exact G.mem_edgeFinset.mpr hu3a
    have hd12 : Disjoint M1 M2 := by
      rw [Finset.disjoint_left]; intro x hx hy
      simp only [M1, M2, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with h | h | h | h <;>
        rw [Sym2.eq_iff] at h <;> simp [e.injective.eq_iff] at h
    have hd13 : Disjoint M1 M3 := by
      rw [Finset.disjoint_left]; intro x hx hy
      simp only [M1, M3, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with h | h | h | h <;>
        rw [Sym2.eq_iff] at h <;> simp [e.injective.eq_iff] at h
    have hd23 : Disjoint M2 M3 := by
      rw [Finset.disjoint_left]; intro x hx hy
      simp only [M2, M3, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with h | h | h | h <;>
        rw [Sym2.eq_iff] at h <;> simp [e.injective.eq_iff] at h
    have hcov : M1 ∪ M2 ∪ M3 = G.edgeFinset := by
      refine Finset.eq_of_subset_of_card_le (union_subset (union_subset hM1s hM2s) hM3s) ?_
      have hGcard : G.edgeFinset.card = 12 := by
        have hhs := G.sum_degrees_eq_twice_card_edges
        simp only [hreg, sum_const, smul_eq_mul, card_univ, hcard] at hhs
        omega
      have hc1 : M1.card = 4 := by
        simp [M1, e.injective.eq_iff]
      have hc2 : M2.card = 4 := by
        simp [M2, e.injective.eq_iff]
      have hc3 : M3.card = 4 := by
        simp [M3, e.injective.eq_iff]
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩),
        card_union_of_disjoint hd12, hc1, hc2, hc3, hGcard]
    apply simpleFourFlow_of_three_matchings G M1 M2 M3 hM1s hM2s hM3s hcov hd12 hd13
    · intro x; rw [← e.apply_symm_apply x]; generalize e.symm x = i
      fin_cases i <;> simp [M1, filter_insert, filter_singleton, e.injective.eq_iff]
    · intro x; rw [← e.apply_symm_apply x]; generalize e.symm x = i
      fin_cases i <;> simp [M2, filter_insert, filter_singleton, e.injective.eq_iff]
    · intro x; rw [← e.apply_symm_apply x]; generalize e.symm x = i
      fin_cases i <;> simp [M3, filter_insert, filter_singleton, e.injective.eq_iff]

end CubicBase

-- Helper: transfer Bridgeless across equivalences
lemma bridgeless_of_equiv {V E V' E' : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    {u v : E → V} {u' v' : E' → V'} (eV : V ≃ V') (eE : E ≃ E')
    (hu : ∀ e, u' (eE e) = eV (u e)) (hv : ∀ e, v' (eE e) = eV (v e))
    (hB : Bridgeless u v) : Bridgeless u' v' := by
  intro A'
  let A : Finset V := A'.preimage eV eV.injective.injOn
  have hc : (cutSet u' v' A').card = (cutSet u v A).card := by
    refine Finset.card_bij (fun e' _ => eE.symm e') ?_ ?_ ?_
    · intro e' he'
      simp only [cutSet, mem_filter, mem_univ, true_and, A, mem_preimage] at he' ⊢
      rw [← hu, ← hv, eE.apply_symm_apply]; exact he'
    · intro a _ b _ hab; exact eE.symm.injective hab
    · intro e he
      refine ⟨eE e, ?_, eE.symm_apply_apply e⟩
      simp only [cutSet, mem_filter, mem_univ, true_and, A, mem_preimage] at he ⊢
      rw [hu, hv]; exact he
  rw [hc]; exact hB A

-- Main induction on (n, m) for all bridgeless multigraphs on n <= 9 vertices
set_option maxHeartbeats 800000 in
theorem exists_fourFlow_le_nine :
    ∀ n : ℕ, n ≤ 9 → ∀ m : ℕ, ∀ (u v : Fin m → Fin n), Bridgeless u v → HasFourFlow u v := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih_n =>
    intro hn9 m
    induction m using Nat.strong_induction_on with
    | h m ih_m =>
      intro u v hB
      have callIH_V : ∀ {V' E' : Type} [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
          (u' v' : E' → V'), Fintype.card V' < n → Bridgeless u' v' → HasFourFlow u' v' := by
        intro V' E' _ _ _ _ u' v' hlt hB'
        let eV := Fintype.equivFin V'
        let eE := Fintype.equivFin E'
        let u'' : Fin (Fintype.card E') → Fin (Fintype.card V') := fun e => eV (u' (eE.symm e))
        let v'' : Fin (Fintype.card E') → Fin (Fintype.card V') := fun e => eV (v' (eE.symm e))
        have hB'' : Bridgeless u'' v'' :=
          bridgeless_of_equiv eV eE (fun e => by simp [u'']) (fun e => by simp [v'']) hB'
        exact hasFourFlow_of_equiv eV eE (fun e => by simp [u'']) (fun e => by simp [v''])
          (ih_n _ hlt (by omega) _ u'' v'' hB'')
      have callIH_E : ∀ {E' : Type} [Fintype E'] [DecidableEq E']
          (u' v' : E' → Fin n), Fintype.card E' < m → Bridgeless u' v' → HasFourFlow u' v' := by
        intro E' _ _ u' v' hlt hB'
        let eE := Fintype.equivFin E'
        let u'' : Fin (Fintype.card E') → Fin n := fun e => u' (eE.symm e)
        let v'' : Fin (Fintype.card E') → Fin n := fun e => v' (eE.symm e)
        have hB'' : Bridgeless u'' v'' :=
          bridgeless_of_equiv (Equiv.refl _) eE (fun e => by simp [u'']) (fun e => by simp [v'']) hB'
        exact hasFourFlow_of_equiv (Equiv.refl _) eE (fun e => by simp [u'']) (fun e => by simp [v''])
          (ih_m _ hlt u'' v'' hB'')
      -- 0. m = 0
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨∅, ∅, fun x => ⟨0, by simp [incCount]⟩, fun x => ⟨0, by simp [incCount]⟩, ?_⟩
        ext e; exact Fin.elim0 e
      -- 1. Loop
      by_cases hloop : ∃ e0 : Fin m, u e0 = v e0
      · obtain ⟨e0, he0⟩ := hloop
        let E' := {e : Fin m // e ≠ e0}
        let u' : E' → Fin n := fun e => u e.1
        let v' : E' → Fin n := fun e => v e.1
        have hB' : Bridgeless u' v' := by
          intro A
          have hc : (cutSet u' v' A).card = (cutSet u v A).card := by
            refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
            · intro e he; simpa [cutSet, u', v'] using he
            · intro a _ b _ hab; exact Subtype.ext hab
            · intro e he
              have hne : e ≠ e0 := by
                rintro rfl
                simp only [cutSet, mem_filter, mem_univ, true_and, he0, ne_eq, not_true_eq_false] at he
              exact ⟨⟨e, hne⟩, by simpa [cutSet, u', v'] using he, rfl⟩
          rw [hc]; exact hB A
        have hcardE' : Fintype.card E' < m := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]; omega
        obtain ⟨S', T', hS', hT', hcov'⟩ := callIH_E u' v' hcardE' hB'
        have hlift : ∀ X' : Finset E', IsEvenSet u' v' X' → IsEvenSet u v (X'.image Subtype.val) := by
          intro X' hX' x
          have h1 : ((X'.image Subtype.val).filter fun e => u e = x).card = (X'.filter fun e => u' e = x).card := by
            refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
            · obtain ⟨e', -, rfl⟩ := mem_image.mp (mem_filter.mp he).1; exact e'.2
            · intro e he
              obtain ⟨hmem, hux⟩ := mem_filter.mp he
              obtain ⟨e', he', rfl⟩ := mem_image.mp hmem
              exact mem_filter.mpr ⟨he', hux⟩
            · intro a _ b _ hab; exact congrArg Subtype.val hab
            · intro e' he'
              exact ⟨e'.1, mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp he').1, (mem_filter.mp he').2⟩, Subtype.ext rfl⟩
          have h2 : ((X'.image Subtype.val).filter fun e => v e = x).card = (X'.filter fun e => v' e = x).card := by
            refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
            · obtain ⟨e', -, rfl⟩ := mem_image.mp (mem_filter.mp he).1; exact e'.2
            · intro e he
              obtain ⟨hmem, hvx⟩ := mem_filter.mp he
              obtain ⟨e', he', rfl⟩ := mem_image.mp hmem
              exact mem_filter.mpr ⟨he', hvx⟩
            · intro a _ b _ hab; exact congrArg Subtype.val hab
            · intro e' he'
              exact ⟨e'.1, mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp he').1, (mem_filter.mp he').2⟩, Subtype.ext rfl⟩
          unfold incCount; rw [h1, h2]; exact hX' x
        have he0S : e0 ∉ S'.image Subtype.val := by
          simp only [mem_image, not_exists, not_and]; intro e' _ h; exact e'.2 h
        refine ⟨insert e0 (S'.image Subtype.val), T'.image Subtype.val,
          incCount_insert_loop he0S he0 (hlift S' hS'), hlift T' hT', ?_⟩
        ext e
        simp only [mem_union, mem_insert, mem_image, mem_univ, iff_true]
        by_cases h : e = e0
        · exact Or.inl (Or.inl h)
        · have : ⟨e, h⟩ ∈ S' ∪ T' := by rw [hcov']; exact mem_univ _
          rcases mem_union.mp this with hs | ht
          · exact Or.inl (Or.inr ⟨⟨e, h⟩, hs, rfl⟩)
          · exact Or.inr ⟨⟨e, h⟩, ht, rfl⟩
      push Not at hloop
      -- 2. Parallel edges
      by_cases hpar : ∃ e1 e2 : Fin m, e1 ≠ e2 ∧ s(u e1, v e1) = s(u e2, v e2)
      · obtain ⟨e1, e2, h12, hpar_eq⟩ := hpar
        let E' := {e : Fin m // e ≠ e1}
        let u' : E' → Fin n := fun e => u e.1
        let v' : E' → Fin n := fun e => v e.1
        by_cases hB' : Bridgeless u' v'
        · have hcardE' : Fintype.card E' < m := by
            rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]; omega
          obtain ⟨S', T', hS', hT', hcov'⟩ := callIH_E u' v' hcardE' hB'
          have hlift : ∀ X' : Finset E', IsEvenSet u' v' X' → IsEvenSet u v (X'.image Subtype.val) := by
            intro X' hX' x
            have h1 : ((X'.image Subtype.val).filter fun e => u e = x).card = (X'.filter fun e => u' e = x).card := by
              refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
              · obtain ⟨e', -, rfl⟩ := mem_image.mp (mem_filter.mp he).1; exact e'.2
              · intro e he
                obtain ⟨hmem, hux⟩ := mem_filter.mp he
                obtain ⟨e', he', rfl⟩ := mem_image.mp hmem
                exact mem_filter.mpr ⟨he', hux⟩
              · intro a _ b _ hab; exact congrArg Subtype.val hab
              · intro e' he'
                exact ⟨e'.1, mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp he').1, (mem_filter.mp he').2⟩, Subtype.ext rfl⟩
            have h2 : ((X'.image Subtype.val).filter fun e => v e = x).card = (X'.filter fun e => v' e = x).card := by
              refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
              · obtain ⟨e', -, rfl⟩ := mem_image.mp (mem_filter.mp he).1; exact e'.2
              · intro e he
                obtain ⟨hmem, hvx⟩ := mem_filter.mp he
                obtain ⟨e', he', rfl⟩ := mem_image.mp hmem
                exact mem_filter.mpr ⟨he', hvx⟩
              · intro a _ b _ hab; exact congrArg Subtype.val hab
              · intro e' he'
                exact ⟨e'.1, mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp he').1, (mem_filter.mp he').2⟩, Subtype.ext rfl⟩
            unfold incCount; rw [h1, h2]; exact hX' x
          let S0 := S'.image Subtype.val
          let T0 := T'.image Subtype.val
          have hS0 : IsEvenSet u v S0 := hlift S' hS'
          have hT0 : IsEvenSet u v T0 := hlift T' hT'
          have hcov0 : ∀ e : Fin m, e ≠ e1 → e ∈ S0 ∨ e ∈ T0 := by
            intro e he
            have : ⟨e, he⟩ ∈ S' ∪ T' := by rw [hcov']; exact mem_univ _
            rcases mem_union.mp this with hs | ht
            · exact Or.inl (mem_image_of_mem _ hs)
            · exact Or.inr (mem_image_of_mem _ ht)
          have he1S0 : e1 ∉ S0 := by simp only [S0, mem_image, not_exists, not_and]; intro x _ h; exact x.2 h
          have he1T0 : e1 ∉ T0 := by simp only [T0, mem_image, not_exists, not_and]; intro x _ h; exact x.2 h
          rcases hcov0 e2 h12.symm with h2S | h2T
          · refine ⟨S0, symmDiff T0 {e1, e2}, hS0, isEvenSet_symmDiff hT0 (isEvenSet_pair h12 hpar_eq), ?_⟩
            ext e
            simp only [mem_union, Finset.mem_symmDiff, mem_insert, mem_singleton, mem_univ, iff_true]
            by_cases h1 : e = e1
            · subst h1; exact Or.inr (Or.inr ⟨Or.inl rfl, he1T0⟩)
            · by_cases h2 : e = e2
              · subst h2; exact Or.inl h2S
              · rcases hcov0 e h1 with hs | ht
                · exact Or.inl hs
                · exact Or.inr (Or.inl ⟨ht, by simp [h1, h2]⟩)
          · refine ⟨symmDiff S0 {e1, e2}, T0, isEvenSet_symmDiff hS0 (isEvenSet_pair h12 hpar_eq), hT0, ?_⟩
            ext e
            simp only [mem_union, Finset.mem_symmDiff, mem_insert, mem_singleton, mem_univ, iff_true]
            by_cases h1 : e = e1
            · subst h1; exact Or.inl (Or.inr ⟨Or.inl rfl, he1S0⟩)
            · by_cases h2 : e = e2
              · subst h2; exact Or.inr h2T
              · rcases hcov0 e h1 with hs | ht
                · exact Or.inl (Or.inl ⟨hs, by simp [h1, h2]⟩)
                · exact Or.inr ht
        · unfold Bridgeless at hB'
          push Not at hB'
          obtain ⟨A, hA1⟩ := hB'
          have hcross1 : (u e1 ∈ A) ≠ (v e1 ∈ A) := by
            by_contra hnc
            have hc : (cutSet u v A).card = (cutSet u' v' A).card := by
              refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
              · rintro rfl; exact (mem_filter.mp he).2 hnc
              · intro e he; simpa [cutSet, u', v'] using he
              · intro a _ b _ hab; exact congrArg Subtype.val hab
              · intro e' he'; exact ⟨e'.1, by simpa [cutSet, u', v'] using he', Subtype.ext rfl⟩
            exact hB A (hc.trans hA1)
          have hcross2 : (u e2 ∈ A) ≠ (v e2 ∈ A) := by
            rcases Sym2.eq_iff.mp hpar_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [← h1, ← h2]; exact hcross1
            · rw [← h1, ← h2]; exact hcross1.symm
          have hcut_eq : cutSet u v A = {e1, e2} := by
            have he2_in : (⟨e2, h12.symm⟩ : E') ∈ cutSet u' v' A :=
              mem_filter.mpr ⟨mem_univ _, hcross2⟩
            obtain ⟨f, hf⟩ := card_eq_one.mp hA1
            have hfe2 : f = ⟨e2, h12.symm⟩ := (mem_singleton.mp (hf ▸ he2_in)).symm
            subst hfe2
            ext e
            simp only [cutSet, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
            constructor
            · intro hce
              by_cases h : e = e1
              · exact Or.inl h
              · right
                have : (⟨e, h⟩ : E') ∈ cutSet u' v' A := mem_filter.mpr ⟨mem_univ _, hce⟩
                rw [hf, mem_singleton] at this
                exact congrArg Subtype.val this
            · rintro (rfl | rfl)
              · exact hcross1
              · exact hcross2
          have hA_lt : A.card < n := by
            by_contra hge
            have hAu : A = Finset.univ := Finset.eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin]; omega)
            subst hAu; simp at hcross1
          have hAc_lt : Aᶜ.card < n := by
            by_contra hge
            have hAe : A = ∅ := by
              have hc := card_add_card_compl A
              rw [Fintype.card_fin] at hc
              exact card_eq_zero.mp (by omega)
            subst hAe; simp at hcross1
          -- Restrict to A and A^c; complement inside A avoids the common endpoint of {e1, e2}
          let EA := {e : Fin m // u e ∈ A ∧ v e ∈ A}
          let EAc := {e : Fin m // u e ∉ A ∧ v e ∉ A}
          let uA : EA → {x : Fin n // x ∈ A} := fun e => ⟨u e.1, e.2.1⟩
          let vA : EA → {x : Fin n // x ∈ A} := fun e => ⟨v e.1, e.2.2⟩
          let uAc : EAc → {x : Fin n // x ∉ A} := fun e => ⟨u e.1, e.2.1⟩
          let vAc : EAc → {x : Fin n // x ∉ A} := fun e => ⟨v e.1, e.2.2⟩
          have hBA : Bridgeless uA vA := by
            intro B
            have hex_end : ∃ w : {x : Fin n // x ∈ A}, w.1 = u e1 ∨ w.1 = v e1 := by
              by_cases huA : u e1 ∈ A
              · exact ⟨⟨u e1, huA⟩, Or.inl rfl⟩
              · exact ⟨⟨v e1, by tauto⟩, Or.inr rfl⟩
            obtain ⟨w, hw⟩ := hex_end
            have hstep : ∀ B0 : Finset {x : Fin n // x ∈ A}, w ∉ B0 → (cutSet uA vA B0).card ≠ 1 := by
              intro B0 hwB
              let B' : Finset (Fin n) := B0.image Subtype.val
              have hB'sub : B' ⊆ A := fun x hx => by obtain ⟨y, -, rfl⟩ := mem_image.mp hx; exact y.2
              have hw_notB' : w.1 ∉ B' := by
                simp only [B', mem_image, not_exists, not_and]
                intro y hy hyeq; exact hwB (Subtype.ext hyeq ▸ hy)
              have he1_notB' : u e1 ∉ B' ∧ v e1 ∉ B' := by
                rcases hw with h | h
                · exact ⟨h ▸ hw_notB', fun hv => hcross1 (by simp [h ▸ w.2, hB'sub hv])⟩
                · exact ⟨fun hu => hcross1 (by simp [h ▸ w.2, hB'sub hu]), h ▸ hw_notB'⟩
              have he2_notB' : u e2 ∉ B' ∧ v e2 ∉ B' := by
                rcases Sym2.eq_iff.mp hpar_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [← h1, ← h2]; exact he1_notB'
                · rw [← h1, ← h2]; exact he1_notB'.symm
              have hc : (cutSet uA vA B0).card = (cutSet u v B').card := by
                refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
                · intro e he
                  simp only [cutSet, mem_filter, mem_univ, true_and, uA, vA, B', mem_image] at he ⊢
                  have hu : (⟨u e.1, e.2.1⟩ ∈ B0) ↔ (∃ a ∈ B0, a.1 = u e.1) :=
                    ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, h⟩ => by
                      have heq : (⟨u e.1, e.2.1⟩ : {x : Fin n // x ∈ A}) = a := Subtype.ext h.symm
                      rwa [heq]⟩
                  have hv : (⟨v e.1, e.2.2⟩ ∈ B0) ↔ (∃ a ∈ B0, a.1 = v e.1) :=
                    ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, h⟩ => by
                      have heq : (⟨v e.1, e.2.2⟩ : {x : Fin n // x ∈ A}) = a := Subtype.ext h.symm
                      rwa [heq]⟩
                  rw [← hu, ← hv]; exact he
                · intro a _ b _ hab; exact Subtype.ext hab
                · intro e he
                  simp only [cutSet, mem_filter, mem_univ, true_and] at he
                  have hne1 : e ≠ e1 := by rintro rfl; exact he (by simp [he1_notB'.1, he1_notB'.2])
                  have hne2 : e ≠ e2 := by rintro rfl; exact he (by simp [he2_notB'.1, he2_notB'.2])
                  have hncut : e ∉ cutSet u v A := by rw [hcut_eq]; simp [hne1, hne2]
                  simp only [cutSet, mem_filter, mem_univ, true_and, not_not] at hncut
                  have hbothA : u e ∈ A ∧ v e ∈ A := by
                    by_cases huB : u e ∈ B'
                    · have huA := hB'sub huB; exact ⟨huA, hncut ▸ huA⟩
                    · have hvB : v e ∈ B' := by by_contra hv; exact he (by simp [huB, hv])
                      have hvA := hB'sub hvB; exact ⟨hncut.symm ▸ hvA, hvA⟩
                  refine ⟨⟨e, hbothA⟩, ?_, rfl⟩
                  simp only [cutSet, mem_filter, mem_univ, true_and, uA, vA, B', mem_image] at he ⊢
                  have hu : (⟨u e, hbothA.1⟩ ∈ B0) ↔ (∃ a ∈ B0, a.1 = u e) :=
                    ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, h⟩ => by rcases a with ⟨a, ha'⟩; dsimp only at h; subst h; exact ha⟩
                  have hv : (⟨v e, hbothA.2⟩ ∈ B0) ↔ (∃ a ∈ B0, a.1 = v e) :=
                    ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, h⟩ => by rcases a with ⟨a, ha'⟩; dsimp only at h; subst h; exact ha⟩
                  rw [hu, hv]; exact he
              rw [hc]; exact hB B'
            by_cases hwB : w ∈ B
            · rw [← cutSet_compl]; exact hstep Bᶜ (by simp [hwB])
            · exact hstep B hwB
          have hBAc : Bridgeless uAc vAc := by
            intro B
            have hex_end : ∃ w : {x : Fin n // x ∉ A}, w.1 = u e1 ∨ w.1 = v e1 := by
              by_cases huA : u e1 ∈ A
              · exact ⟨⟨v e1, by tauto⟩, Or.inr rfl⟩
              · exact ⟨⟨u e1, huA⟩, Or.inl rfl⟩
            obtain ⟨w, hw⟩ := hex_end
            have hstep : ∀ B0 : Finset {x : Fin n // x ∉ A}, w ∉ B0 → (cutSet uAc vAc B0).card ≠ 1 := by
              intro B0 hwB
              let B' : Finset (Fin n) := B0.image Subtype.val
              have hB'sub : ∀ x ∈ B', x ∉ A := fun x hx => by obtain ⟨y, -, rfl⟩ := mem_image.mp hx; exact y.2
              have hw_notB' : w.1 ∉ B' := by
                simp only [B', mem_image, not_exists, not_and]
                intro y hy hyeq; exact hwB (Subtype.ext hyeq ▸ hy)
              have he1_notB' : u e1 ∉ B' ∧ v e1 ∉ B' := by
                rcases hw with h | h
                · exact ⟨h ▸ hw_notB', fun hv => hcross1 (by simp [h ▸ w.2, hB'sub _ hv])⟩
                · exact ⟨fun hu => hcross1 (by simp [h ▸ w.2, hB'sub _ hu]), h ▸ hw_notB'⟩
              have he2_notB' : u e2 ∉ B' ∧ v e2 ∉ B' := by
                rcases Sym2.eq_iff.mp hpar_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [← h1, ← h2]; exact he1_notB'
                · rw [← h1, ← h2]; exact he1_notB'.symm
              have hc : (cutSet uAc vAc B0).card = (cutSet u v B').card := by
                refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
                · intro e he
                  simp only [cutSet, mem_filter, mem_univ, true_and, uAc, vAc, B', mem_image] at he ⊢
                  have hu : (⟨u e.1, e.2.1⟩ ∈ B0) ↔ (∃ a ∈ B0, a.1 = u e.1) :=
                    ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, h⟩ => by
                      have heq : (⟨u e.1, e.2.1⟩ : {x : Fin n // x ∉ A}) = a := Subtype.ext h.symm
                      rwa [heq]⟩
                  have hv : (⟨v e.1, e.2.2⟩ ∈ B0) ↔ (∃ a ∈ B0, a.1 = v e.1) :=
                    ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, h⟩ => by
                      have heq : (⟨v e.1, e.2.2⟩ : {x : Fin n // x ∉ A}) = a := Subtype.ext h.symm
                      rwa [heq]⟩
                  rw [← hu, ← hv]; exact he
                · intro a _ b _ hab; exact Subtype.ext hab
                · intro e he
                  simp only [cutSet, mem_filter, mem_univ, true_and] at he
                  have hne1 : e ≠ e1 := by rintro rfl; exact he (by simp [he1_notB'.1, he1_notB'.2])
                  have hne2 : e ≠ e2 := by rintro rfl; exact he (by simp [he2_notB'.1, he2_notB'.2])
                  have hncut : e ∉ cutSet u v A := by rw [hcut_eq]; simp [hne1, hne2]
                  simp only [cutSet, mem_filter, mem_univ, true_and, not_not] at hncut
                  have hbothAc : u e ∉ A ∧ v e ∉ A := by
                    by_cases huB : u e ∈ B'
                    · have huAc := hB'sub _ huB; exact ⟨huAc, fun hv => huAc (hncut.mpr hv)⟩
                    · have hvB : v e ∈ B' := by by_contra hv; exact he (by simp [huB, hv])
                      have hvAc := hB'sub _ hvB; exact ⟨fun hu => hvAc (hncut.mp hu), hvAc⟩
                  refine ⟨⟨e, hbothAc⟩, ?_, rfl⟩
                  simp only [cutSet, mem_filter, mem_univ, true_and, uAc, vAc, B', mem_image] at he ⊢
                  have hu : (⟨u e, hbothAc.1⟩ ∈ B0) ↔ (∃ a ∈ B0, a.1 = u e) :=
                    ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, h⟩ => by rcases a with ⟨a, ha'⟩; dsimp only at h; subst h; exact ha⟩
                  have hv : (⟨v e, hbothAc.2⟩ ∈ B0) ↔ (∃ a ∈ B0, a.1 = v e) :=
                    ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, h⟩ => by rcases a with ⟨a, ha'⟩; dsimp only at h; subst h; exact ha⟩
                  rw [hu, hv]; exact he
              rw [hc]; exact hB B'
            by_cases hwB : w ∈ B
            · rw [← cutSet_compl]; exact hstep Bᶜ (by simp [hwB])
            · exact hstep B hwB
          obtain ⟨SA, TA, hSA, hTA, hcovA⟩ := callIH_V uA vA (by simp [hA_lt]) hBA
          obtain ⟨SAc, TAc, hSAc, hTAc, hcovAc⟩ := callIH_V uAc vAc (by simpa [Fintype.card_subtype_compl, card_compl] using hAc_lt) hBAc
          have hliftA : ∀ (XA : Finset EA) (XAc : Finset EAc),
              IsEvenSet uA vA XA → IsEvenSet uAc vAc XAc →
              IsEvenSet u v (XA.image Subtype.val ∪ XAc.image Subtype.val) := by
            intro XA XAc hXA hXAc x
            by_cases hxA : x ∈ A
            · have h1 : (((XA.image Subtype.val ∪ XAc.image Subtype.val)).filter fun e => u e = x).card =
                  (XA.filter fun e => uA e = ⟨x, hxA⟩).card := by
                refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
                · rcases mem_union.mp (mem_filter.mp he).1 with h | h
                  · obtain ⟨e', -, rfl⟩ := mem_image.mp h; exact e'.2
                  · obtain ⟨e', -, rfl⟩ := mem_image.mp h
                    exact (e'.2.1 ((mem_filter.mp he).2.symm ▸ hxA)).elim
                · intro e he
                  obtain ⟨hmem, hux⟩ := mem_filter.mp he
                  rcases mem_union.mp hmem with h | h
                  · obtain ⟨e', he', rfl⟩ := mem_image.mp h
                    exact mem_filter.mpr ⟨he', Subtype.ext hux⟩
                  · obtain ⟨e', -, rfl⟩ := mem_image.mp h
                    exact (e'.2.1 (hux.symm ▸ hxA)).elim
                · intro a _ b _ hab; exact congrArg Subtype.val hab
                · intro e' he'
                  obtain ⟨he'X, hux⟩ := mem_filter.mp he'
                  exact ⟨e'.1, mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ he'X), congrArg Subtype.val hux⟩, Subtype.ext rfl⟩
              have h2 : (((XA.image Subtype.val ∪ XAc.image Subtype.val)).filter fun e => v e = x).card =
                  (XA.filter fun e => vA e = ⟨x, hxA⟩).card := by
                refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
                · rcases mem_union.mp (mem_filter.mp he).1 with h | h
                  · obtain ⟨e', -, rfl⟩ := mem_image.mp h; exact e'.2
                  · obtain ⟨e', -, rfl⟩ := mem_image.mp h
                    exact (e'.2.2 ((mem_filter.mp he).2.symm ▸ hxA)).elim
                · intro e he
                  obtain ⟨hmem, hvx⟩ := mem_filter.mp he
                  rcases mem_union.mp hmem with h | h
                  · obtain ⟨e', he', rfl⟩ := mem_image.mp h
                    exact mem_filter.mpr ⟨he', Subtype.ext hvx⟩
                  · obtain ⟨e', -, rfl⟩ := mem_image.mp h
                    exact (e'.2.2 (hvx.symm ▸ hxA)).elim
                · intro a _ b _ hab; exact congrArg Subtype.val hab
                · intro e' he'
                  obtain ⟨he'X, hvx⟩ := mem_filter.mp he'
                  exact ⟨e'.1, mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ he'X), congrArg Subtype.val hvx⟩, Subtype.ext rfl⟩
              unfold incCount; rw [h1, h2]; exact hXA ⟨x, hxA⟩
            · have h1 : (((XA.image Subtype.val ∪ XAc.image Subtype.val)).filter fun e => u e = x).card =
                  (XAc.filter fun e => uAc e = ⟨x, hxA⟩).card := by
                refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
                · rcases mem_union.mp (mem_filter.mp he).1 with h | h
                  · obtain ⟨e', -, rfl⟩ := mem_image.mp h
                    exact (hxA ((mem_filter.mp he).2 ▸ e'.2.1)).elim
                  · obtain ⟨e', -, rfl⟩ := mem_image.mp h; exact e'.2
                · intro e he
                  obtain ⟨hmem, hux⟩ := mem_filter.mp he
                  rcases mem_union.mp hmem with h | h
                  · obtain ⟨e', -, rfl⟩ := mem_image.mp h
                    exact (hxA (hux ▸ e'.2.1)).elim
                  · obtain ⟨e', he', rfl⟩ := mem_image.mp h
                    exact mem_filter.mpr ⟨he', Subtype.ext hux⟩
                · intro a _ b _ hab; exact congrArg Subtype.val hab
                · intro e' he'
                  obtain ⟨he'X, hux⟩ := mem_filter.mp he'
                  exact ⟨e'.1, mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ he'X), congrArg Subtype.val hux⟩, Subtype.ext rfl⟩
              have h2 : (((XA.image Subtype.val ∪ XAc.image Subtype.val)).filter fun e => v e = x).card =
                  (XAc.filter fun e => vAc e = ⟨x, hxA⟩).card := by
                refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
                · rcases mem_union.mp (mem_filter.mp he).1 with h | h
                  · obtain ⟨e', -, rfl⟩ := mem_image.mp h
                    exact (hxA ((mem_filter.mp he).2 ▸ e'.2.2)).elim
                  · obtain ⟨e', -, rfl⟩ := mem_image.mp h; exact e'.2
                · intro e he
                  obtain ⟨hmem, hvx⟩ := mem_filter.mp he
                  rcases mem_union.mp hmem with h | h
                  · obtain ⟨e', -, rfl⟩ := mem_image.mp h
                    exact (hxA (hvx ▸ e'.2.2)).elim
                  · obtain ⟨e', he', rfl⟩ := mem_image.mp h
                    exact mem_filter.mpr ⟨he', Subtype.ext hvx⟩
                · intro a _ b _ hab; exact congrArg Subtype.val hab
                · intro e' he'
                  obtain ⟨he'X, hvx⟩ := mem_filter.mp he'
                  exact ⟨e'.1, mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ he'X), congrArg Subtype.val hvx⟩, Subtype.ext rfl⟩
              unfold incCount; rw [h1, h2]; exact hXAc ⟨x, hxA⟩
          let S0 := SA.image Subtype.val ∪ SAc.image Subtype.val
          let T0 := TA.image Subtype.val ∪ TAc.image Subtype.val
          have he1_not : e1 ∉ S0 := by
            simp only [S0, mem_union, mem_image, not_or, not_exists, not_and]
            exact ⟨fun e' _ h => by subst h; exact hcross1 (by simp [e'.2.1, e'.2.2]),
                   fun e' _ h => by subst h; exact hcross1 (by simp [e'.2.1, e'.2.2])⟩
          have he2_not : e2 ∉ S0 := by
            simp only [S0, mem_union, mem_image, not_or, not_exists, not_and]
            exact ⟨fun e' _ h => by subst h; exact hcross2 (by simp [e'.2.1, e'.2.2]),
                   fun e' _ h => by subst h; exact hcross2 (by simp [e'.2.1, e'.2.2])⟩
          refine ⟨insert e1 (insert e2 S0), T0,
            incCount_insert_pair h12 he1_not he2_not hpar_eq (hliftA SA SAc hSA hSAc),
            hliftA TA TAc hTA hTAc, ?_⟩
          ext e
          simp only [S0, T0, mem_union, mem_insert, mem_image, mem_univ, iff_true]
          by_cases h1 : e = e1
          · exact Or.inl (Or.inl h1)
          · by_cases h2 : e = e2
            · exact Or.inl (Or.inr (Or.inl h2))
            · have hncut : e ∉ cutSet u v A := by rw [hcut_eq]; simp [h1, h2]
              simp only [cutSet, mem_filter, mem_univ, true_and, not_not] at hncut
              by_cases huA : u e ∈ A
              · have hvA : v e ∈ A := hncut.mp huA
                have : (⟨e, ⟨huA, hvA⟩⟩ : EA) ∈ SA ∪ TA := by rw [hcovA]; exact mem_univ _
                rcases mem_union.mp this with hs | ht
                · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨_, hs, rfl⟩)))
                · exact Or.inr (Or.inl ⟨_, ht, rfl⟩)
              · have hvA : v e ∉ A := fun hv => huA (hncut.mpr hv)
                have : (⟨e, ⟨huA, hvA⟩⟩ : EAc) ∈ SAc ∪ TAc := by rw [hcovAc]; exact mem_univ _
                rcases mem_union.mp this with hs | ht
                · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨_, hs, rfl⟩)))
                · exact Or.inr (Or.inr ⟨_, ht, rfl⟩)
      push Not at hpar
      -- 3. Disconnected (0-cut)
      by_cases hdisc : ∃ A : Finset (Fin n), 1 ≤ A.card ∧ 1 ≤ Aᶜ.card ∧ (cutSet u v A).card = 0
      · obtain ⟨A, hA1, hAc1, hcut0⟩ := hdisc
        have hcut_empty : ∀ e : Fin m, (u e ∈ A) ↔ (v e ∈ A) := by
          intro e
          by_contra h
          have : e ∈ cutSet u v A := mem_filter.mpr ⟨mem_univ _, fun heq => h (iff_of_eq heq)⟩
          have hpos : 0 < (cutSet u v A).card := card_pos.mpr ⟨e, this⟩
          omega
        have hA_lt : A.card < n := by have := card_add_card_compl A; rw [Fintype.card_fin] at this; omega
        have hAc_lt : Aᶜ.card < n := by have := card_add_card_compl A; rw [Fintype.card_fin] at this; omega
        let EA := {e : Fin m // u e ∈ A ∧ v e ∈ A}
        let EAc := {e : Fin m // u e ∉ A ∧ v e ∉ A}
        let uA : EA → {x : Fin n // x ∈ A} := fun e => ⟨u e.1, e.2.1⟩
        let vA : EA → {x : Fin n // x ∈ A} := fun e => ⟨v e.1, e.2.2⟩
        let uAc : EAc → {x : Fin n // x ∉ A} := fun e => ⟨u e.1, e.2.1⟩
        let vAc : EAc → {x : Fin n // x ∉ A} := fun e => ⟨v e.1, e.2.2⟩
        have hBA : Bridgeless uA vA := by
          intro B
          let B' : Finset (Fin n) := B.image Subtype.val
          have hB'sub : B' ⊆ A := fun x hx => by obtain ⟨y, -, rfl⟩ := mem_image.mp hx; exact y.2
          have hc : (cutSet uA vA B).card = (cutSet u v B').card := by
            refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
            · intro e he
              simp only [cutSet, mem_filter, mem_univ, true_and, uA, vA, B', mem_image] at he ⊢
              have hu : (⟨u e.1, e.2.1⟩ ∈ B) ↔ (∃ a ∈ B, a.1 = u e.1) :=
                ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, h⟩ => by rcases a with ⟨a, ha'⟩; dsimp only at h; subst h; exact ha⟩
              have hv : (⟨v e.1, e.2.2⟩ ∈ B) ↔ (∃ a ∈ B, a.1 = v e.1) :=
                ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, h⟩ => by rcases a with ⟨a, ha'⟩; dsimp only at h; subst h; exact ha⟩
              rw [← hu, ← hv]; exact he
            · intro a _ b _ hab; exact Subtype.ext hab
            · intro e he
              simp only [cutSet, mem_filter, mem_univ, true_and] at he
              have hbothA : u e ∈ A ∧ v e ∈ A := by
                by_cases huB : u e ∈ B'
                · have huA := hB'sub huB; exact ⟨huA, (hcut_empty e).mp huA⟩
                · have hvB : v e ∈ B' := by by_contra hv; exact he (by simp [huB, hv])
                  have hvA := hB'sub hvB; exact ⟨(hcut_empty e).mpr hvA, hvA⟩
              refine ⟨⟨e, hbothA⟩, ?_, rfl⟩
              simp only [cutSet, mem_filter, mem_univ, true_and, uA, vA, B', mem_image] at he ⊢
              have hu : (⟨u e, hbothA.1⟩ ∈ B) ↔ (∃ a ∈ B, a.1 = u e) :=
                ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, h⟩ => by rcases a with ⟨a, ha'⟩; dsimp only at h; subst h; exact ha⟩
              have hv : (⟨v e, hbothA.2⟩ ∈ B) ↔ (∃ a ∈ B, a.1 = v e) :=
                ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, h⟩ => by rcases a with ⟨a, ha'⟩; dsimp only at h; subst h; exact ha⟩
              rw [hu, hv]; exact he
          rw [hc]; exact hB B'
        have hBAc : Bridgeless uAc vAc := by
          intro B
          let B' : Finset (Fin n) := B.image Subtype.val
          have hB'sub : ∀ x ∈ B', x ∉ A := fun x hx => by obtain ⟨y, -, rfl⟩ := mem_image.mp hx; exact y.2
          have hc : (cutSet uAc vAc B).card = (cutSet u v B').card := by
            refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
            · intro e he
              simp only [cutSet, mem_filter, mem_univ, true_and, uAc, vAc, B', mem_image] at he ⊢
              have hu : (⟨u e.1, e.2.1⟩ ∈ B) ↔ (∃ a ∈ B, a.1 = u e.1) :=
                ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, h⟩ => by rcases a with ⟨a, ha'⟩; dsimp only at h; subst h; exact ha⟩
              have hv : (⟨v e.1, e.2.2⟩ ∈ B) ↔ (∃ a ∈ B, a.1 = v e.1) :=
                ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, h⟩ => by rcases a with ⟨a, ha'⟩; dsimp only at h; subst h; exact ha⟩
              rw [← hu, ← hv]; exact he
            · intro a _ b _ hab; exact Subtype.ext hab
            · intro e he
              simp only [cutSet, mem_filter, mem_univ, true_and] at he
              have hbothAc : u e ∉ A ∧ v e ∉ A := by
                by_cases huB : u e ∈ B'
                · have huAc := hB'sub _ huB; exact ⟨huAc, fun hv => huAc ((hcut_empty e).mpr hv)⟩
                · have hvB : v e ∈ B' := by by_contra hv; exact he (by simp [huB, hv])
                  have hvAc := hB'sub _ hvB; exact ⟨fun hu => hvAc ((hcut_empty e).mp hu), hvAc⟩
              refine ⟨⟨e, hbothAc⟩, ?_, rfl⟩
              simp only [cutSet, mem_filter, mem_univ, true_and, uAc, vAc, B', mem_image] at he ⊢
              have hu : (⟨u e, hbothAc.1⟩ ∈ B) ↔ (∃ a ∈ B, a.1 = u e) :=
                ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, h⟩ => by rcases a with ⟨a, ha'⟩; dsimp only at h; subst h; exact ha⟩
              have hv : (⟨v e, hbothAc.2⟩ ∈ B) ↔ (∃ a ∈ B, a.1 = v e) :=
                ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, h⟩ => by rcases a with ⟨a, ha'⟩; dsimp only at h; subst h; exact ha⟩
              rw [hu, hv]; exact he
          rw [hc]; exact hB B'
        obtain ⟨SA, TA, hSA, hTA, hcovA⟩ := callIH_V uA vA (by simp [hA_lt]) hBA
        obtain ⟨SAc, TAc, hSAc, hTAc, hcovAc⟩ := callIH_V uAc vAc (by simpa [Fintype.card_subtype_compl, card_compl] using hAc_lt) hBAc
        have hliftA : ∀ (XA : Finset EA) (XAc : Finset EAc),
            IsEvenSet uA vA XA → IsEvenSet uAc vAc XAc →
            IsEvenSet u v (XA.image Subtype.val ∪ XAc.image Subtype.val) := by
          intro XA XAc hXA hXAc x
          by_cases hxA : x ∈ A
          · have h1 : (((XA.image Subtype.val ∪ XAc.image Subtype.val)).filter fun e => u e = x).card =
                (XA.filter fun e => uA e = ⟨x, hxA⟩).card := by
              refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
              · rcases mem_union.mp (mem_filter.mp he).1 with h | h
                · obtain ⟨e', -, rfl⟩ := mem_image.mp h; exact e'.2
                · obtain ⟨e', -, rfl⟩ := mem_image.mp h
                  exact (e'.2.1 ((mem_filter.mp he).2.symm ▸ hxA)).elim
              · intro e he
                obtain ⟨hmem, hux⟩ := mem_filter.mp he
                rcases mem_union.mp hmem with h | h
                · obtain ⟨e', he', rfl⟩ := mem_image.mp h
                  exact mem_filter.mpr ⟨he', Subtype.ext hux⟩
                · obtain ⟨e', -, rfl⟩ := mem_image.mp h
                  exact (e'.2.1 (hux.symm ▸ hxA)).elim
              · intro a _ b _ hab; exact congrArg Subtype.val hab
              · intro e' he'
                obtain ⟨he'X, hux⟩ := mem_filter.mp he'
                exact ⟨e'.1, mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ he'X), congrArg Subtype.val hux⟩, Subtype.ext rfl⟩
            have h2 : (((XA.image Subtype.val ∪ XAc.image Subtype.val)).filter fun e => v e = x).card =
                (XA.filter fun e => vA e = ⟨x, hxA⟩).card := by
              refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
              · rcases mem_union.mp (mem_filter.mp he).1 with h | h
                · obtain ⟨e', -, rfl⟩ := mem_image.mp h; exact e'.2
                · obtain ⟨e', -, rfl⟩ := mem_image.mp h
                  exact (e'.2.2 ((mem_filter.mp he).2.symm ▸ hxA)).elim
              · intro e he
                obtain ⟨hmem, hvx⟩ := mem_filter.mp he
                rcases mem_union.mp hmem with h | h
                · obtain ⟨e', he', rfl⟩ := mem_image.mp h
                  exact mem_filter.mpr ⟨he', Subtype.ext hvx⟩
                · obtain ⟨e', -, rfl⟩ := mem_image.mp h
                  exact (e'.2.2 (hvx.symm ▸ hxA)).elim
              · intro a _ b _ hab; exact congrArg Subtype.val hab
              · intro e' he'
                obtain ⟨he'X, hvx⟩ := mem_filter.mp he'
                exact ⟨e'.1, mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ he'X), congrArg Subtype.val hvx⟩, Subtype.ext rfl⟩
            unfold incCount; rw [h1, h2]; exact hXA ⟨x, hxA⟩
          · have h1 : (((XA.image Subtype.val ∪ XAc.image Subtype.val)).filter fun e => u e = x).card =
                (XAc.filter fun e => uAc e = ⟨x, hxA⟩).card := by
              refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
              · rcases mem_union.mp (mem_filter.mp he).1 with h | h
                · obtain ⟨e', -, rfl⟩ := mem_image.mp h
                  exact (hxA ((mem_filter.mp he).2 ▸ e'.2.1)).elim
                · obtain ⟨e', -, rfl⟩ := mem_image.mp h; exact e'.2
              · intro e he
                obtain ⟨hmem, hux⟩ := mem_filter.mp he
                rcases mem_union.mp hmem with h | h
                · obtain ⟨e', -, rfl⟩ := mem_image.mp h
                  exact (hxA (hux ▸ e'.2.1)).elim
                · obtain ⟨e', he', rfl⟩ := mem_image.mp h
                  exact mem_filter.mpr ⟨he', Subtype.ext hux⟩
              · intro a _ b _ hab; exact congrArg Subtype.val hab
              · intro e' he'
                obtain ⟨he'X, hux⟩ := mem_filter.mp he'
                exact ⟨e'.1, mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ he'X), congrArg Subtype.val hux⟩, Subtype.ext rfl⟩
            have h2 : (((XA.image Subtype.val ∪ XAc.image Subtype.val)).filter fun e => v e = x).card =
                (XAc.filter fun e => vAc e = ⟨x, hxA⟩).card := by
              refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
              · rcases mem_union.mp (mem_filter.mp he).1 with h | h
                · obtain ⟨e', -, rfl⟩ := mem_image.mp h
                  exact (hxA ((mem_filter.mp he).2 ▸ e'.2.2)).elim
                · obtain ⟨e', -, rfl⟩ := mem_image.mp h; exact e'.2
              · intro e he
                obtain ⟨hmem, hvx⟩ := mem_filter.mp he
                rcases mem_union.mp hmem with h | h
                · obtain ⟨e', -, rfl⟩ := mem_image.mp h
                  exact (hxA (hvx ▸ e'.2.2)).elim
                · obtain ⟨e', he', rfl⟩ := mem_image.mp h
                  exact mem_filter.mpr ⟨he', Subtype.ext hvx⟩
              · intro a _ b _ hab; exact congrArg Subtype.val hab
              · intro e' he'
                obtain ⟨he'X, hvx⟩ := mem_filter.mp he'
                exact ⟨e'.1, mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ he'X), congrArg Subtype.val hvx⟩, Subtype.ext rfl⟩
            unfold incCount; rw [h1, h2]; exact hXAc ⟨x, hxA⟩
        refine ⟨SA.image Subtype.val ∪ SAc.image Subtype.val, TA.image Subtype.val ∪ TAc.image Subtype.val,
          hliftA SA SAc hSA hSAc, hliftA TA TAc hTA hTAc, ?_⟩
        ext e
        simp only [mem_union, mem_image, mem_univ, iff_true]
        by_cases huA : u e ∈ A
        · have hvA : v e ∈ A := (hcut_empty e).mp huA
          have : (⟨e, ⟨huA, hvA⟩⟩ : EA) ∈ SA ∪ TA := by rw [hcovA]; exact mem_univ _
          rcases mem_union.mp this with hs | ht
          · exact Or.inl (Or.inl ⟨_, hs, rfl⟩)
          · exact Or.inr (Or.inl ⟨_, ht, rfl⟩)
        · have hvA : v e ∉ A := fun hv => huA ((hcut_empty e).mpr hv)
          have : (⟨e, ⟨huA, hvA⟩⟩ : EAc) ∈ SAc ∪ TAc := by rw [hcovAc]; exact mem_univ _
          rcases mem_union.mp this with hs | ht
          · exact Or.inl (Or.inr ⟨_, hs, rfl⟩)
          · exact Or.inr (Or.inr ⟨_, ht, rfl⟩)
      push Not at hdisc
      -- 4. Non-trivial 2-edge-cut
      by_cases hcut2 : ∃ W : Finset (Fin n), 2 ≤ W.card ∧ 2 ≤ Wᶜ.card ∧ (cutSet u v W).card = 2
      · obtain ⟨W, hW2, hWc2, hWcut⟩ := hcut2
        have hV1 : Fintype.card (Option {x : Fin n // x ∉ W}) < n := by
          rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
          have := card_add_card_compl W; rw [Fintype.card_fin] at this; omega
        have hV2 : Fintype.card (Option {x : Fin n // x ∈ W}) < n := by
          rw [Fintype.card_option, Fintype.card_coe]
          have := card_add_card_compl W; rw [Fintype.card_fin] at this; omega
        exact glue_cut2 W hWcut
          (callIH_V _ _ hV1 (contract_bridgeless hB W))
          (callIH_V _ _ hV2 (contract_bridgeless_in hB W))
      push Not at hcut2
      -- 5. Non-trivial 3-edge-cut
      by_cases hcut3 : ∃ W : Finset (Fin n), 2 ≤ W.card ∧ 2 ≤ Wᶜ.card ∧ (cutSet u v W).card = 3
      · obtain ⟨W, hW2, hWc2, hWcut⟩ := hcut3
        have hV1 : Fintype.card (Option {x : Fin n // x ∉ W}) < n := by
          rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
          have := card_add_card_compl W; rw [Fintype.card_fin] at this; omega
        have hV2 : Fintype.card (Option {x : Fin n // x ∈ W}) < n := by
          rw [Fintype.card_option, Fintype.card_coe]
          have := card_add_card_compl W; rw [Fintype.card_fin] at this; omega
        exact glue_cut3 W hWcut
          (callIH_V _ _ hV1 (contract_bridgeless hB W))
          (callIH_V _ _ hV2 (contract_bridgeless_in hB W))
      push Not at hcut3
      -- Helper: for any x, incCount univ x = (cutSet {x}).card (since no loops!)
      have hdeg_eq_cut : ∀ x : Fin n, incCount u v Finset.univ x = (cutSet u v {x}).card := by
        intro x
        have hdisj : Disjoint (Finset.univ.filter fun e => u e = x) (Finset.univ.filter fun e => v e = x) := by
          rw [Finset.disjoint_left]
          intro e hu hv
          exact hloop e ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
        unfold incCount
        rw [← card_union_of_disjoint hdisj]
        congr 1
        ext e
        simp only [mem_union, cutSet, mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · intro heq; exact hloop e (heq.mp rfl).symm
          · intro heq; exact hloop e (heq.mpr rfl)
        · intro h; by_cases hu : u e = x
          · exact Or.inl hu
          · exact Or.inr (by tauto)
      -- Helper: 2 <= n (since m > 0 and no loops)
      have hn2 : 2 ≤ n := by
        have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
        let e0 : Fin m := ⟨0, hmpos⟩
        have hne : u e0 ≠ v e0 := hloop e0
        have hle : ({u e0, v e0} : Finset (Fin n)).card ≤ n := by
          simpa using card_le_univ ({u e0, v e0} : Finset (Fin n))
        rw [card_pair hne] at hle; exact hle
      -- Every vertex has degree >= 2
      have hdeg_ge2 : ∀ x : Fin n, 2 ≤ incCount u v Finset.univ x := by
        intro x
        rw [hdeg_eq_cut x]
        have hne1 : (cutSet u v {x}).card ≠ 1 := hB {x}
        have hne0 : (cutSet u v {x}).card ≠ 0 := by
          have hc1 : ({x} : Finset (Fin n)).card = 1 := card_singleton x
          have hcc : ({x} : Finset (Fin n))ᶜ.card = n - 1 := by
            rw [card_compl, hc1, Fintype.card_fin]
          exact hdisc {x} (by omega) (by omega)
        omega
      -- 6. Vertex of degree 2
      by_cases hdeg2 : ∃ x : Fin n, incCount u v Finset.univ x = 2
      · obtain ⟨x, hx2⟩ := hdeg2
        rw [hdeg_eq_cut] at hx2
        obtain ⟨e1, e2, h12, hcutx⟩ := card_eq_two.mp hx2
        have hinc1 : u e1 = x ∨ v e1 = x := by
          have h := (mem_filter.mp (hcutx.symm ▸ mem_insert_self e1 {e2})).2
          simp only [mem_singleton] at h; tauto
        have hinc2 : u e2 = x ∨ v e2 = x := by
          have h := (mem_filter.mp (hcutx.symm ▸ mem_insert_of_mem (mem_singleton_self e2))).2
          simp only [mem_singleton] at h; tauto
        let y1 : Fin n := if u e1 = x then v e1 else u e1
        let y2 : Fin n := if u e2 = x then v e2 else u e2
        have hy1x : y1 ≠ x := by
          dsimp only [y1]; split_ifs with h
          · exact (h ▸ hloop e1).symm
          · exact h
        have hy2x : y2 ≠ x := by
          dsimp only [y2]; split_ifs with h
          · exact (h ▸ hloop e2).symm
          · exact h
        have he1_ends : s(u e1, v e1) = s(x, y1) := by
          dsimp only [y1]; split_ifs with h
          · rw [h]
          · rw [hinc1.resolve_left h, Sym2.eq_swap]
        have he2_ends : s(u e2, v e2) = s(x, y2) := by
          dsimp only [y2]; split_ifs with h
          · rw [h]
          · rw [hinc2.resolve_left h, Sym2.eq_swap]
        have hother_nx : ∀ e : Fin m, e ≠ e1 → e ≠ e2 → u e ≠ x ∧ v e ≠ x := by
          intro e h1 h2
          have hnot : e ∉ cutSet u v {x} := by rw [hcutx]; simp [h1, h2]
          simp only [cutSet, mem_filter, mem_univ, true_and, mem_singleton, not_not] at hnot
          exact ⟨fun hu => hloop e (hu.trans (hnot.mp hu).symm), fun hv => hloop e ((hnot.mpr hv).trans hv.symm)⟩
        let V' := {z : Fin n // z ≠ x}
        let E' := {e : Fin m // e ≠ e1}
        let u' : E' → V' := fun e =>
          if h : e.1 = e2 then ⟨y1, hy1x⟩ else ⟨u e.1, (hother_nx e.1 e.2 h).1⟩
        let v' : E' → V' := fun e =>
          if h : e.1 = e2 then ⟨y2, hy2x⟩ else ⟨v e.1, (hother_nx e.1 e.2 h).2⟩
        have hB' : Bridgeless u' v' := by
          intro B
          let B0 : Finset (Fin n) := B.image Subtype.val
          have hxB0 : x ∉ B0 := by simp only [B0, mem_image, not_exists, not_and]; intro z _ h; exact z.2 h
          have hmemB : ∀ (z : Fin n) (hz : z ≠ x), (⟨z, hz⟩ ∈ B) ↔ z ∈ B0 := by
            intro z hz
            simp only [B0, mem_image]
            exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, h⟩ => by rcases a with ⟨a, ha'⟩; dsimp only at h; subst h; exact ha⟩
          by_cases hy1B : y1 ∈ B0 <;> by_cases hy2B : y2 ∈ B0
          · -- Both y1, y2 in B0: compare with insert x B0
            have hc : (cutSet u' v' B).card = (cutSet u v (insert x B0)).card := by
              refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
              · intro e he
                simp only [cutSet, mem_filter, mem_univ, true_and, u', v'] at he ⊢
                by_cases h2 : e.1 = e2
                · simp only [h2, ↓reduceDIte, hmemB, hy1B, hy2B, ne_eq, not_true_eq_false] at he
                · simp only [h2, ↓reduceDIte, hmemB] at he
                  have hux := (hother_nx e.1 e.2 h2).1
                  have hvx := (hother_nx e.1 e.2 h2).2
                  simpa [mem_insert, hux, hvx] using he
              · intro a _ b _ hab; exact Subtype.ext hab
              · intro e he
                simp only [cutSet, mem_filter, mem_univ, true_and, mem_insert] at he
                have hne1 : e ≠ e1 := by
                  rintro rfl
                  rcases Sym2.eq_iff.mp he1_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · simp [h1, h2, hy1B] at he
                  · simp [h1, h2, hy1B] at he
                have hne2 : e ≠ e2 := by
                  rintro rfl
                  rcases Sym2.eq_iff.mp he2_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · simp [h1, h2, hy2B] at he
                  · simp [h1, h2, hy2B] at he
                refine ⟨⟨e, hne1⟩, ?_, rfl⟩
                simp only [cutSet, mem_filter, mem_univ, true_and, u', v', hne2, ↓reduceDIte, hmemB]
                have hux := (hother_nx e hne1 hne2).1
                have hvx := (hother_nx e hne1 hne2).2
                simpa [hux, hvx] using he
            rw [hc]; exact hB (insert x B0)
          · -- y1 ∈ B0, y2 ∉ B0: compare with B0 (e2 in G' replaces e1 in G)
            have hc : (cutSet u' v' B).card = (cutSet u v B0).card := by
              refine Finset.card_bij (fun e _ => if e.1 = e2 then e1 else e.1) ?_ ?_ ?_
              · intro e he
                simp only [cutSet, mem_filter, mem_univ, true_and, u', v'] at he ⊢
                by_cases h2 : e.1 = e2
                · simp only [h2, ↓reduceIte]
                  rcases Sym2.eq_iff.mp he1_ends with ⟨ha, hb⟩ | ⟨ha, hb⟩
                  · simp [ha, hb, hxB0, hy1B]
                  · simp [ha, hb, hxB0, hy1B]
                · simp only [h2, ↓reduceIte, ↓reduceDIte, hmemB] at he ⊢
                  exact he
              · intro a _ b _ hab
                split_ifs at hab with ha hb
                · exact Subtype.ext (ha.trans hb.symm)
                · exact (b.2 hab.symm).elim
                · exact (a.2 hab).elim
                · exact Subtype.ext hab
              · intro e he
                simp only [cutSet, mem_filter, mem_univ, true_and] at he
                have hne2 : e ≠ e2 := by
                  rintro rfl
                  rcases Sym2.eq_iff.mp he2_ends with ⟨ha, hb⟩ | ⟨ha, hb⟩
                  · simp [ha, hb, hxB0, hy2B] at he
                  · simp [ha, hb, hxB0, hy2B] at he
                by_cases h1 : e = e1
                · subst h1
                  refine ⟨⟨e2, h12.symm⟩, ?_, by simp⟩
                  simp only [cutSet, mem_filter, mem_univ, true_and, u', v', ↓reduceDIte, hmemB, hy1B, hy2B]
                  decide
                · refine ⟨⟨e, h1⟩, ?_, by simp [hne2]⟩
                  simp only [cutSet, mem_filter, mem_univ, true_and, u', v', hne2, ↓reduceDIte, hmemB]
                  exact he
            rw [hc]; exact hB B0
          · -- y1 ∉ B0, y2 ∈ B0: compare with B0 (e2 in G' matches e2 in G)
            have hc : (cutSet u' v' B).card = (cutSet u v B0).card := by
              refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
              · intro e he
                simp only [cutSet, mem_filter, mem_univ, true_and, u', v'] at he ⊢
                by_cases h2 : e.1 = e2
                · subst h2
                  rcases Sym2.eq_iff.mp he2_ends with ⟨ha, hb⟩ | ⟨ha, hb⟩
                  · simp [ha, hb, hxB0, hy2B]
                  · simp [ha, hb, hxB0, hy2B]
                · simp only [h2, ↓reduceDIte, hmemB] at he
                  exact he
              · intro a _ b _ hab; exact Subtype.ext hab
              · intro e he
                simp only [cutSet, mem_filter, mem_univ, true_and] at he
                have hne1 : e ≠ e1 := by
                  rintro rfl
                  rcases Sym2.eq_iff.mp he1_ends with ⟨ha, hb⟩ | ⟨ha, hb⟩
                  · simp [ha, hb, hxB0, hy1B] at he
                  · simp [ha, hb, hxB0, hy1B] at he
                refine ⟨⟨e, hne1⟩, ?_, rfl⟩
                simp only [cutSet, mem_filter, mem_univ, true_and, u', v']
                by_cases h2 : e = e2
                · simp only [h2, ↓reduceDIte, hmemB, hy1B, hy2B]; decide
                · simp only [h2, ↓reduceDIte, hmemB]; exact he
            rw [hc]; exact hB B0
          · -- Both y1, y2 ∉ B0: compare with B0
            have hc : (cutSet u' v' B).card = (cutSet u v B0).card := by
              refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
              · intro e he
                simp only [cutSet, mem_filter, mem_univ, true_and, u', v'] at he ⊢
                by_cases h2 : e.1 = e2
                · simp only [h2, ↓reduceDIte, hmemB, hy1B, hy2B, ne_eq, not_true_eq_false] at he
                · simp only [h2, ↓reduceDIte, hmemB] at he
                  exact he
              · intro a _ b _ hab; exact Subtype.ext hab
              · intro e he
                simp only [cutSet, mem_filter, mem_univ, true_and] at he
                have hne1 : e ≠ e1 := by
                  rintro rfl
                  rcases Sym2.eq_iff.mp he1_ends with ⟨ha, hb⟩ | ⟨ha, hb⟩
                  · simp [ha, hb, hxB0, hy1B] at he
                  · simp [ha, hb, hxB0, hy1B] at he
                have hne2 : e ≠ e2 := by
                  rintro rfl
                  rcases Sym2.eq_iff.mp he2_ends with ⟨ha, hb⟩ | ⟨ha, hb⟩
                  · simp [ha, hb, hxB0, hy2B] at he
                  · simp [ha, hb, hxB0, hy2B] at he
                refine ⟨⟨e, hne1⟩, ?_, rfl⟩
                simp only [cutSet, mem_filter, mem_univ, true_and, u', v', hne2, ↓reduceDIte, hmemB]
                exact he
            rw [hc]; exact hB B0
        have hV'lt : Fintype.card V' < n := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]; omega
        obtain ⟨S', T', hS', hT', hcov'⟩ := callIH_V u' v' hV'lt hB'
        let e2' : E' := ⟨e2, h12.symm⟩
        let liftX (X' : Finset E') : Finset (Fin m) :=
          if e2' ∈ X' then insert e1 (X'.image Subtype.val) else X'.image Subtype.val
        have hlift_even : ∀ X' : Finset E', IsEvenSet u' v' X' → IsEvenSet u v (liftX X') := by
          intro X' hX' z
          have hnot1 : e1 ∉ X'.image Subtype.val := by
            simp only [mem_image, not_exists, not_and]; intro e' _ h; exact e'.2 h
          by_cases hzx : z = x
          · subst z
            by_cases h2in : e2' ∈ X'
            · simp only [liftX, h2in, ↓reduceIte]
              have hrest : incCount u v ((X'.image Subtype.val).erase e2) x = 0 := by
                unfold incCount
                have hu0 : (((X'.image Subtype.val).erase e2).filter fun e => u e = x) = ∅ := by
                  ext e; simp only [mem_filter, mem_erase, mem_image, notMem_empty, iff_false]
                  rintro ⟨⟨hne2, ⟨e', _, rfl⟩⟩, hux⟩
                  exact (hother_nx e'.1 e'.2 hne2).1 hux
                have hv0 : (((X'.image Subtype.val).erase e2).filter fun e => v e = x) = ∅ := by
                  ext e; simp only [mem_filter, mem_erase, mem_image, notMem_empty, iff_false]
                  rintro ⟨⟨hne2, ⟨e', _, rfl⟩⟩, hvx⟩
                  exact (hother_nx e'.1 e'.2 hne2).2 hvx
                rw [hu0, hv0]; simp
              have he2_mem : e2 ∈ X'.image Subtype.val := mem_image_of_mem _ h2in
              have heq_ins : insert e1 (X'.image Subtype.val) = insert e1 (insert e2 ((X'.image Subtype.val).erase e2)) := by
                rw [insert_erase he2_mem]
              rw [heq_ins, incCount_insert_one (by rw [insert_erase he2_mem]; exact hnot1),
                incCount_insert_one (notMem_erase e2 _), hrest]
              have h1v : (if u e1 = x then 1 else 0) + (if v e1 = x then 1 else 0) = 1 := by
                rcases Sym2.eq_iff.mp he1_ends with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · simp [ha, hb, hy1x]
                · simp [ha, hb, hy1x]
              have h2v : (if u e2 = x then 1 else 0) + (if v e2 = x then 1 else 0) = 1 := by
                rcases Sym2.eq_iff.mp he2_ends with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · simp [ha, hb, hy2x]
                · simp [ha, hb, hy2x]
              refine ⟨1, ?_⟩; omega
            · simp only [liftX, h2in, ↓reduceIte]
              have he2_not : e2 ∉ X'.image Subtype.val := by
                simp only [mem_image, not_exists, not_and]; intro e' he' h
                have heq' : e' = e2' := Subtype.ext h
                exact h2in (heq' ▸ he')
              have hu0 : ((X'.image Subtype.val).filter fun e => u e = x) = ∅ := by
                ext e; simp only [mem_filter, mem_image, notMem_empty, iff_false]
                rintro ⟨⟨e', he', rfl⟩, hux⟩
                have hne2 : e'.1 ≠ e2 := fun h => he2_not (h ▸ mem_image_of_mem _ he')
                exact (hother_nx e'.1 e'.2 hne2).1 hux
              have hv0 : ((X'.image Subtype.val).filter fun e => v e = x) = ∅ := by
                ext e; simp only [mem_filter, mem_image, notMem_empty, iff_false]
                rintro ⟨⟨e', he', rfl⟩, hvx⟩
                have hne2 : e'.1 ≠ e2 := fun h => he2_not (h ▸ mem_image_of_mem _ he')
                exact (hother_nx e'.1 e'.2 hne2).2 hvx
              unfold incCount; rw [hu0, hv0]; exact ⟨0, rfl⟩
          · -- z ≠ x: incCount u v (liftX X') z = incCount u' v' X' ⟨z, hzx⟩
            let X0 := X'.erase e2'
            have hsame : incCount u v (X0.image Subtype.val) z = incCount u' v' X0 ⟨z, hzx⟩ := by
              have h1 : ((X0.image Subtype.val).filter fun e => u e = z).card =
                  (X0.filter fun e => u' e = ⟨z, hzx⟩).card := by
                refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
                · obtain ⟨e', -, rfl⟩ := mem_image.mp (mem_filter.mp he).1; exact e'.2
                · intro e he
                  obtain ⟨hmem, huz⟩ := mem_filter.mp he
                  obtain ⟨e', he', rfl⟩ := mem_image.mp hmem
                  have hne2 : e'.1 ≠ e2 := fun h => (mem_erase.mp he').1 (Subtype.ext h)
                  exact mem_filter.mpr ⟨he', by simp [u', hne2, huz]⟩
                · intro a _ b _ hab; exact congrArg Subtype.val hab
                · intro e' he'
                  obtain ⟨he'0, huz⟩ := mem_filter.mp he'
                  have hne2 : e'.1 ≠ e2 := fun h => (mem_erase.mp he'0).1 (Subtype.ext h)
                  simp only [u', hne2, ↓reduceDIte] at huz
                  exact ⟨e'.1, mem_filter.mpr ⟨mem_image_of_mem _ he'0, congrArg Subtype.val huz⟩, Subtype.ext rfl⟩
              have h2 : ((X0.image Subtype.val).filter fun e => v e = z).card =
                  (X0.filter fun e => v' e = ⟨z, hzx⟩).card := by
                refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
                · obtain ⟨e', -, rfl⟩ := mem_image.mp (mem_filter.mp he).1; exact e'.2
                · intro e he
                  obtain ⟨hmem, hvz⟩ := mem_filter.mp he
                  obtain ⟨e', he', rfl⟩ := mem_image.mp hmem
                  have hne2 : e'.1 ≠ e2 := fun h => (mem_erase.mp he').1 (Subtype.ext h)
                  exact mem_filter.mpr ⟨he', by simp [v', hne2, hvz]⟩
                · intro a _ b _ hab; exact congrArg Subtype.val hab
                · intro e' he'
                  obtain ⟨he'0, hvz⟩ := mem_filter.mp he'
                  have hne2 : e'.1 ≠ e2 := fun h => (mem_erase.mp he'0).1 (Subtype.ext h)
                  simp only [v', hne2, ↓reduceDIte] at hvz
                  exact ⟨e'.1, mem_filter.mpr ⟨mem_image_of_mem _ he'0, congrArg Subtype.val hvz⟩, Subtype.ext rfl⟩
              unfold incCount; rw [h1, h2]
            by_cases h2in : e2' ∈ X'
            · simp only [liftX, h2in, ↓reduceIte]
              have hX'eq : X' = insert e2' X0 := (insert_erase h2in).symm
              have himg_eq : X'.image Subtype.val = insert e2 (X0.image Subtype.val) := by
                rw [hX'eq, image_insert]
              have he2_not0 : e2 ∉ X0.image Subtype.val := by
                simp only [X0, mem_image, mem_erase, not_exists, not_and]
                rintro e' ⟨hne, _⟩ h; exact hne (Subtype.ext h)
              have he1_not0 : e1 ∉ insert e2 (X0.image Subtype.val) := by
                rw [← himg_eq]; exact hnot1
              rw [himg_eq, incCount_insert_one he1_not0, incCount_insert_one he2_not0, hsame]
              have hX'z := hX' ⟨z, hzx⟩
              rw [hX'eq, incCount_insert_one (notMem_erase e2' X')] at hX'z
              have he1c : (if u e1 = z then 1 else 0) + (if v e1 = z then 1 else 0) =
                  (if u' e2' = ⟨z, hzx⟩ then 1 else 0) := by
                have hu2 : u' e2' = ⟨y1, hy1x⟩ := by simp [u', e2']
                rw [hu2]
                rcases Sym2.eq_iff.mp he1_ends with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · by_cases hy : y1 = z
                  · subst hy; simp [ha, hb, Ne.symm hzx]
                  · simp [ha, hb, hy, Ne.symm hzx, show (⟨y1, hy1x⟩ : V') ≠ ⟨z, hzx⟩ from fun h => hy (congrArg Subtype.val h)]
                · by_cases hy : y1 = z
                  · subst hy; simp [ha, hb, Ne.symm hzx]
                  · simp [ha, hb, hy, Ne.symm hzx, show (⟨y1, hy1x⟩ : V') ≠ ⟨z, hzx⟩ from fun h => hy (congrArg Subtype.val h)]
              have he2c : (if u e2 = z then 1 else 0) + (if v e2 = z then 1 else 0) =
                  (if v' e2' = ⟨z, hzx⟩ then 1 else 0) := by
                have hv2 : v' e2' = ⟨y2, hy2x⟩ := by simp [v', e2']
                rw [hv2]
                rcases Sym2.eq_iff.mp he2_ends with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · by_cases hy : y2 = z
                  · subst hy; simp [ha, hb, Ne.symm hzx]
                  · simp [ha, hb, hy, Ne.symm hzx, show (⟨y2, hy2x⟩ : V') ≠ ⟨z, hzx⟩ from fun h => hy (congrArg Subtype.val h)]
                · by_cases hy : y2 = z
                  · subst hy; simp [ha, hb, Ne.symm hzx]
                  · simp [ha, hb, hy, Ne.symm hzx, show (⟨y2, hy2x⟩ : V') ≠ ⟨z, hzx⟩ from fun h => hy (congrArg Subtype.val h)]
              have heq_cnt : incCount u' v' X0 ⟨z, hzx⟩ + (if u e2 = z then 1 else 0) +
                  (if v e2 = z then 1 else 0) + (if u e1 = z then 1 else 0) + (if v e1 = z then 1 else 0) =
                  incCount u' v' X0 ⟨z, hzx⟩ + (if u' e2' = ⟨z, hzx⟩ then 1 else 0) +
                  (if v' e2' = ⟨z, hzx⟩ then 1 else 0) := by omega
              rw [heq_cnt]; exact hX'z
            · simp only [liftX, h2in, ↓reduceIte]
              have hX0eq : X0 = X' := erase_eq_of_notMem h2in
              rw [← hX0eq, hsame, hX0eq]; exact hX' ⟨z, hzx⟩
        refine ⟨liftX S', liftX T', hlift_even S' hS', hlift_even T' hT', ?_⟩
        ext e
        simp only [mem_union, mem_univ, iff_true]
        by_cases h1 : e = e1
        · subst h1
          have h2cov : e2' ∈ S' ∨ e2' ∈ T' := mem_union.mp (by rw [hcov']; exact mem_univ e2')
          rcases h2cov with hs | ht
          · exact Or.inl (by simp [liftX, hs])
          · exact Or.inr (by simp [liftX, ht])
        · have hecov : (⟨e, h1⟩ : E') ∈ S' ∨ (⟨e, h1⟩ : E') ∈ T' := mem_union.mp (by rw [hcov']; exact mem_univ (⟨e, h1⟩ : E'))
          rcases hecov with hs | ht
          · left; dsimp only [liftX]; split_ifs
            · exact mem_insert_of_mem (mem_image_of_mem _ hs)
            · exact mem_image_of_mem _ hs
          · right; dsimp only [liftX]; split_ifs
            · exact mem_insert_of_mem (mem_image_of_mem _ ht)
            · exact mem_image_of_mem _ ht
      push Not at hdeg2
      -- 7. Vertex of degree >= 4 (split two edges off x)
      by_cases hdeg4 : ∃ x : Fin n, 4 ≤ incCount u v Finset.univ x
      · obtain ⟨x, hx4⟩ := hdeg4
        rw [hdeg_eq_cut] at hx4
        have hgt1 : 1 < (cutSet u v {x}).card := by omega
        obtain ⟨e1, he1, e2, he2, h12⟩ := Finset.one_lt_card.mp hgt1
        have hinc1 : u e1 = x ∨ v e1 = x := by
          have h := (mem_filter.mp he1).2; simp only [mem_singleton] at h; tauto
        have hinc2 : u e2 = x ∨ v e2 = x := by
          have h := (mem_filter.mp he2).2; simp only [mem_singleton] at h; tauto
        let y1 : Fin n := if u e1 = x then v e1 else u e1
        let y2 : Fin n := if u e2 = x then v e2 else u e2
        have hy1x : y1 ≠ x := by
          dsimp only [y1]; split_ifs with h
          · exact (h ▸ hloop e1).symm
          · exact h
        have hy2x : y2 ≠ x := by
          dsimp only [y2]; split_ifs with h
          · exact (h ▸ hloop e2).symm
          · exact h
        have he1_ends : s(u e1, v e1) = s(x, y1) := by
          dsimp only [y1]; split_ifs with h
          · rw [h]
          · rw [hinc1.resolve_left h, Sym2.eq_swap]
        have he2_ends : s(u e2, v e2) = s(x, y2) := by
          dsimp only [y2]; split_ifs with h
          · rw [h]
          · rw [hinc2.resolve_left h, Sym2.eq_swap]
        have hy12 : y1 ≠ y2 := by
          intro heq
          exact hpar e1 e2 h12 (he1_ends.trans (heq ▸ he2_ends.symm))
        let E' := {e : Fin m // e ≠ e1}
        let u' : E' → Fin n := fun e => if e.1 = e2 then y1 else u e.1
        let v' : E' → Fin n := fun e => if e.1 = e2 then y2 else v e.1
        have hB' : Bridgeless u' v' := by
          intro A
          have hstep : ∀ B : Finset (Fin n), x ∉ B → (cutSet u' v' B).card ≠ 1 := by
            intro B hxB
            by_cases hy1B : y1 ∈ B <;> by_cases hy2B : y2 ∈ B
            · -- Both y1, y2 in B and x ∉ B: if cutSet u' v' B has card 1, then cutSet u v B has card 3!
              intro hcard1
              have hne1_in : e1 ∈ cutSet u v B := by
                simp only [cutSet, mem_filter, mem_univ, true_and]
                rcases Sym2.eq_iff.mp he1_ends with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · simp [ha, hb, hxB, hy1B]
                · simp [ha, hb, hxB, hy1B]
              have hne2_in : e2 ∈ cutSet u v B := by
                simp only [cutSet, mem_filter, mem_univ, true_and]
                rcases Sym2.eq_iff.mp he2_ends with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · simp [ha, hb, hxB, hy2B]
                · simp [ha, hb, hxB, hy2B]
              have hcut_eq : cutSet u v B = insert e1 (insert e2 ((cutSet u' v' B).image Subtype.val)) := by
                ext e
                simp only [cutSet, mem_filter, mem_univ, true_and, mem_insert, mem_image, u', v']
                constructor
                · intro hce
                  by_cases h1 : e = e1
                  · exact Or.inl h1
                  · by_cases h2 : e = e2
                    · exact Or.inr (Or.inl h2)
                    · right; right; refine ⟨⟨e, h1⟩, ?_, rfl⟩
                      simpa [h2] using hce
                · rintro (rfl | rfl | ⟨e', he', rfl⟩)
                  · simpa [cutSet] using hne1_in
                  · simpa [cutSet] using hne2_in
                  · by_cases h2 : e'.1 = e2
                    · simp [h2, hy1B, hy2B] at he'
                    · simpa [h2] using he'
              have he1_not : e1 ∉ insert e2 ((cutSet u' v' B).image Subtype.val) := by
                simp only [mem_insert, mem_image, not_or, not_exists, not_and]
                exact ⟨h12, fun e' _ h => e'.2 h⟩
              have he2_not : e2 ∉ (cutSet u' v' B).image Subtype.val := by
                simp only [mem_image, not_exists, not_and]
                intro e' he' h
                simp only [cutSet, mem_filter, mem_univ, true_and, u', v', h, ↓reduceIte, hy1B, hy2B,
                  ne_eq, not_true_eq_false] at he'
              have hBcut3 : (cutSet u v B).card = 3 := by
                rw [hcut_eq, card_insert_of_notMem he1_not, card_insert_of_notMem he2_not,
                  card_image_of_injective _ Subtype.val_injective, hcard1]
              have hBge2 : 2 ≤ B.card := by
                have hsub : {y1, y2} ⊆ B := by
                  intro z hz; simp only [mem_insert, mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                have := card_le_card hsub; rw [card_pair hy12] at this; exact this
              have hBcge2 : 2 ≤ Bᶜ.card := by
                have hxBc : x ∈ Bᶜ := mem_compl.mpr hxB
                have hge1 : 1 ≤ Bᶜ.card := card_pos.mpr ⟨x, hxBc⟩
                by_contra hlt2
                have hBc1 : Bᶜ.card = 1 := by omega
                have hBceq : Bᶜ = {x} := (Finset.eq_singleton_iff_unique_mem.mpr ⟨hxBc, fun z hz => by
                  obtain ⟨w, hw⟩ := card_eq_one.mp hBc1
                  rw [hw, mem_singleton] at hxBc hz; exact hz.trans hxBc.symm⟩)
                have hcut_eq' : (cutSet u v B).card = (cutSet u v {x}).card := by
                  rw [← cutSet_compl, hBceq]
                omega
              exact hcut3 B hBge2 hBcge2 hBcut3
            · -- y1 ∈ B, y2 ∉ B: e2 in G' replaces e1 in G
              have hc : (cutSet u' v' B).card = (cutSet u v B).card := by
                refine Finset.card_bij (fun e _ => if e.1 = e2 then e1 else e.1) ?_ ?_ ?_
                · intro e he
                  simp only [cutSet, mem_filter, mem_univ, true_and, u', v'] at he ⊢
                  by_cases h2 : e.1 = e2
                  · simp only [h2, ↓reduceIte]
                    rcases Sym2.eq_iff.mp he1_ends with ⟨ha, hb⟩ | ⟨ha, hb⟩
                    · simp [ha, hb, hxB, hy1B]
                    · simp [ha, hb, hxB, hy1B]
                  · simpa [h2] using he
                · intro a _ b _ hab
                  split_ifs at hab with ha hb
                  · exact Subtype.ext (ha.trans hb.symm)
                  · exact (b.2 hab.symm).elim
                  · exact (a.2 hab).elim
                  · exact Subtype.ext hab
                · intro e he
                  simp only [cutSet, mem_filter, mem_univ, true_and] at he
                  have hne2 : e ≠ e2 := by
                    rintro rfl
                    rcases Sym2.eq_iff.mp he2_ends with ⟨ha, hb⟩ | ⟨ha, hb⟩
                    · simp [ha, hb, hxB, hy2B] at he
                    · simp [ha, hb, hxB, hy2B] at he
                  by_cases h1 : e = e1
                  · subst h1
                    refine ⟨⟨e2, h12.symm⟩, ?_, by simp⟩
                    simp only [cutSet, mem_filter, mem_univ, true_and, u', v', ↓reduceIte, hy1B, hy2B]
                    decide
                  · refine ⟨⟨e, h1⟩, ?_, by simp [hne2]⟩
                    simp only [cutSet, mem_filter, mem_univ, true_and, u', v', hne2, ↓reduceIte]
                    exact he
              rw [hc]; exact hB B
            · -- y1 ∉ B, y2 ∈ B: e2 in G' matches e2 in G
              have hc : (cutSet u' v' B).card = (cutSet u v B).card := by
                refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
                · intro e he
                  simp only [cutSet, mem_filter, mem_univ, true_and, u', v'] at he ⊢
                  by_cases h2 : e.1 = e2
                  · subst h2
                    rcases Sym2.eq_iff.mp he2_ends with ⟨ha, hb⟩ | ⟨ha, hb⟩
                    · simp [ha, hb, hxB, hy2B]
                    · simp [ha, hb, hxB, hy2B]
                  · simpa [h2] using he
                · intro a _ b _ hab; exact Subtype.ext hab
                · intro e he
                  simp only [cutSet, mem_filter, mem_univ, true_and] at he
                  have hne1 : e ≠ e1 := by
                    rintro rfl
                    rcases Sym2.eq_iff.mp he1_ends with ⟨ha, hb⟩ | ⟨ha, hb⟩
                    · simp [ha, hb, hxB, hy1B] at he
                    · simp [ha, hb, hxB, hy1B] at he
                  refine ⟨⟨e, hne1⟩, ?_, rfl⟩
                  simp only [cutSet, mem_filter, mem_univ, true_and, u', v']
                  by_cases h2 : e = e2
                  · simp [h2, hy1B, hy2B]
                  · simpa [h2] using he
              rw [hc]; exact hB B
            · -- Both y1, y2 ∉ B: exact bijection
              have hc : (cutSet u' v' B).card = (cutSet u v B).card := by
                refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
                · intro e he
                  simp only [cutSet, mem_filter, mem_univ, true_and, u', v'] at he ⊢
                  by_cases h2 : e.1 = e2
                  · simp [h2, hy1B, hy2B] at he
                  · simpa [h2] using he
                · intro a _ b _ hab; exact Subtype.ext hab
                · intro e he
                  simp only [cutSet, mem_filter, mem_univ, true_and] at he
                  have hne1 : e ≠ e1 := by
                    rintro rfl
                    rcases Sym2.eq_iff.mp he1_ends with ⟨ha, hb⟩ | ⟨ha, hb⟩
                    · simp [ha, hb, hxB, hy1B] at he
                    · simp [ha, hb, hxB, hy1B] at he
                  have hne2 : e ≠ e2 := by
                    rintro rfl
                    rcases Sym2.eq_iff.mp he2_ends with ⟨ha, hb⟩ | ⟨ha, hb⟩
                    · simp [ha, hb, hxB, hy2B] at he
                    · simp [ha, hb, hxB, hy2B] at he
                  refine ⟨⟨e, hne1⟩, ?_, rfl⟩
                  simp only [cutSet, mem_filter, mem_univ, true_and, u', v', hne2, ↓reduceIte]
                  exact he
              rw [hc]; exact hB B
          by_cases hxA : x ∈ A
          · rw [← cutSet_compl]; exact hstep Aᶜ (by simp [hxA])
          · exact hstep A hxA
        have hE'lt : Fintype.card E' < m := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]; omega
        obtain ⟨S', T', hS', hT', hcov'⟩ := callIH_E u' v' hE'lt hB'
        let e2' : E' := ⟨e2, h12.symm⟩
        let liftX (X' : Finset E') : Finset (Fin m) :=
          if e2' ∈ X' then insert e1 (X'.image Subtype.val) else X'.image Subtype.val
        have hlift_even : ∀ X' : Finset E', IsEvenSet u' v' X' → IsEvenSet u v (liftX X') := by
          intro X' hX' z
          have hnot1 : e1 ∉ X'.image Subtype.val := by
            simp only [mem_image, not_exists, not_and]; intro e' _ h; exact e'.2 h
          let X0 := X'.erase e2'
          have hsame : incCount u v (X0.image Subtype.val) z = incCount u' v' X0 z := by
            have h1 : ((X0.image Subtype.val).filter fun e => u e = z).card =
                (X0.filter fun e => u' e = z).card := by
              refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
              · obtain ⟨e', -, rfl⟩ := mem_image.mp (mem_filter.mp he).1; exact e'.2
              · intro e he
                obtain ⟨hmem, huz⟩ := mem_filter.mp he
                obtain ⟨e', he', rfl⟩ := mem_image.mp hmem
                have hne2 : e'.1 ≠ e2 := fun h => (mem_erase.mp he').1 (Subtype.ext h)
                exact mem_filter.mpr ⟨he', by simp [u', hne2, huz]⟩
              · intro a _ b _ hab; exact congrArg Subtype.val hab
              · intro e' he'
                obtain ⟨he'0, huz⟩ := mem_filter.mp he'
                have hne2 : e'.1 ≠ e2 := fun h => (mem_erase.mp he'0).1 (Subtype.ext h)
                simp only [u', hne2, ↓reduceIte] at huz
                exact ⟨e'.1, mem_filter.mpr ⟨mem_image_of_mem _ he'0, huz⟩, Subtype.ext rfl⟩
            have h2 : ((X0.image Subtype.val).filter fun e => v e = z).card =
                (X0.filter fun e => v' e = z).card := by
              refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
              · obtain ⟨e', -, rfl⟩ := mem_image.mp (mem_filter.mp he).1; exact e'.2
              · intro e he
                obtain ⟨hmem, hvz⟩ := mem_filter.mp he
                obtain ⟨e', he', rfl⟩ := mem_image.mp hmem
                have hne2 : e'.1 ≠ e2 := fun h => (mem_erase.mp he').1 (Subtype.ext h)
                exact mem_filter.mpr ⟨he', by simp [v', hne2, hvz]⟩
              · intro a _ b _ hab; exact congrArg Subtype.val hab
              · intro e' he'
                obtain ⟨he'0, hvz⟩ := mem_filter.mp he'
                have hne2 : e'.1 ≠ e2 := fun h => (mem_erase.mp he'0).1 (Subtype.ext h)
                simp only [v', hne2, ↓reduceIte] at hvz
                exact ⟨e'.1, mem_filter.mpr ⟨mem_image_of_mem _ he'0, hvz⟩, Subtype.ext rfl⟩
            unfold incCount; rw [h1, h2]
          by_cases h2in : e2' ∈ X'
          · simp only [liftX, h2in, ↓reduceIte]
            have hX'eq : X' = insert e2' X0 := (insert_erase h2in).symm
            have himg_eq : X'.image Subtype.val = insert e2 (X0.image Subtype.val) := by
              rw [hX'eq, image_insert]
            have he2_not0 : e2 ∉ X0.image Subtype.val := by
              simp only [X0, mem_image, mem_erase, not_exists, not_and]
              rintro e' ⟨hne, _⟩ h; exact hne (Subtype.ext h)
            have he1_not0 : e1 ∉ insert e2 (X0.image Subtype.val) := by
              rw [← himg_eq]; exact hnot1
            rw [himg_eq, incCount_insert_one he1_not0, incCount_insert_one he2_not0, hsame]
            have hX'z := hX' z
            rw [hX'eq, incCount_insert_one (notMem_erase e2' X')] at hX'z
            have hu2 : u' e2' = y1 := by simp [u', e2']
            have hv2 : v' e2' = y2 := by simp [v', e2']
            rw [hu2, hv2] at hX'z
            have hdiff : (if u e1 = z then 1 else 0) + (if v e1 = z then 1 else 0) +
                ((if u e2 = z then 1 else 0) + (if v e2 = z then 1 else 0)) =
                (if y1 = z then 1 else 0) + (if y2 = z then 1 else 0) + 2 * (if x = z then 1 else 0) := by
              have h1v : (if u e1 = z then 1 else 0) + (if v e1 = z then 1 else 0) =
                  (if x = z then 1 else 0) + (if y1 = z then 1 else 0) := by
                rcases Sym2.eq_iff.mp he1_ends with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · rw [ha, hb]
                · rw [ha, hb]; omega
              have h2v : (if u e2 = z then 1 else 0) + (if v e2 = z then 1 else 0) =
                  (if x = z then 1 else 0) + (if y2 = z then 1 else 0) := by
                rcases Sym2.eq_iff.mp he2_ends with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · rw [ha, hb]
                · rw [ha, hb]; omega
              omega
            obtain ⟨k, hk⟩ := hX'z
            refine ⟨k + (if x = z then 1 else 0), ?_⟩
            have hk' : incCount u' v' X0 z + (if y1 = z then 1 else 0) + (if y2 = z then 1 else 0) = k + k := hk
            omega
          · simp only [liftX, h2in, ↓reduceIte]
            have hX0eq : X0 = X' := erase_eq_of_notMem h2in
            rw [← hX0eq, hsame, hX0eq]; exact hX' z
        refine ⟨liftX S', liftX T', hlift_even S' hS', hlift_even T' hT', ?_⟩
        ext e
        simp only [mem_union, mem_univ, iff_true]
        by_cases h1 : e = e1
        · subst h1
          have h2cov : e2' ∈ S' ∨ e2' ∈ T' := mem_union.mp (by rw [hcov']; exact mem_univ e2')
          rcases h2cov with hs | ht
          · exact Or.inl (by simp [liftX, hs])
          · exact Or.inr (by simp [liftX, ht])
        · have hecov : (⟨e, h1⟩ : E') ∈ S' ∨ (⟨e, h1⟩ : E') ∈ T' := mem_union.mp (by rw [hcov']; exact mem_univ (⟨e, h1⟩ : E'))
          rcases hecov with hs | ht
          · left; dsimp only [liftX]; split_ifs
            · exact mem_insert_of_mem (mem_image_of_mem _ hs)
            · exact mem_image_of_mem _ hs
          · right; dsimp only [liftX]; split_ifs
            · exact mem_insert_of_mem (mem_image_of_mem _ ht)
            · exact mem_image_of_mem _ ht
      push Not at hdeg4
      -- 8. Now EVERY vertex has degree 3, no loops, no parallel edges, no nontrivial 3-edge-cut!
      have hdeg3 : ∀ x : Fin n, incCount u v Finset.univ x = 3 := by
        intro x; have := hdeg_ge2 x; have := hdeg2 x; have := hdeg4 x; omega
      let G : SimpleGraph (Fin n) :=
        { Adj := fun a b => ∃ e : Fin m, s(u e, v e) = s(a, b)
          symm := ⟨by intro a b h; rcases h with ⟨e, he⟩; exact ⟨e, he.trans Sym2.eq_swap⟩⟩
          loopless := ⟨by
            intro a h; rcases h with ⟨e, he⟩
            rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hloop e (h1.trans h2.symm)
            · exact hloop e (h1.trans h2.symm)⟩ }
      have hGdeg : ∀ x : Fin n, G.degree x = 3 := by
        intro x
        rw [← G.card_neighborFinset_eq_degree]
        have hbij : (G.neighborFinset x).card = (cutSet u v {x}).card := by
          refine Finset.card_bij (fun y hy => Classical.choose ((G.mem_neighborFinset x y).mp hy)) ?_ ?_ ?_
          · intro y hy
            have he := Classical.choose_spec ((G.mem_neighborFinset x y).mp hy)
            have hne_xy : x ≠ y := G.ne_of_adj ((G.mem_neighborFinset x y).mp hy)
            simp only [cutSet, mem_filter, mem_univ, true_and, mem_singleton]
            rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · intro heq; exact hne_xy (h2.symm.trans (heq.mp h1)).symm
            · intro heq; exact hne_xy (h1.symm.trans (heq.mpr h2)).symm
          · intro y1 hy1 y2 hy2 heq
            have h1 := Classical.choose_spec ((G.mem_neighborFinset x y1).mp hy1)
            have h2 := Classical.choose_spec ((G.mem_neighborFinset x y2).mp hy2)
            rw [heq] at h1
            have hs : s(x, y1) = s(x, y2) := h1.symm.trans h2
            rcases Sym2.eq_iff.mp hs with ⟨-, h⟩ | ⟨h, -⟩
            · exact h
            · exact (G.ne_of_adj ((G.mem_neighborFinset x y2).mp hy2) h).elim
          · intro e he
            simp only [cutSet, mem_filter, mem_univ, true_and, mem_singleton] at he
            let y := if u e = x then v e else u e
            have hxy : s(u e, v e) = s(x, y) := by
              dsimp only [y]; split_ifs with hu
              · rw [hu]
              · have hv : v e = x := by tauto
                rw [hv, Sym2.eq_swap]
            have hadj : G.Adj x y := ⟨e, hxy⟩
            refine ⟨y, (G.mem_neighborFinset x y).mpr hadj, ?_⟩
            have hch := Classical.choose_spec hadj
            by_contra hne
            exact hpar _ e hne (hch.trans hxy.symm)
        rw [hbij, ← hdeg_eq_cut, hdeg3 x]
      have hG_to_M : HasSimpleFourFlow G → HasFourFlow u v := by
        rintro ⟨SG, TG, hSGsub, hTGsub, hSGeven, hTGeven, hcovG⟩
        let pull (XG : Finset (Sym2 (Fin n))) : Finset (Fin m) :=
          Finset.univ.filter fun e => s(u e, v e) ∈ XG
        have hpull_even : ∀ XG : Finset (Sym2 (Fin n)), XG ⊆ G.edgeFinset →
            (∀ x : Fin n, Even (XG.filter (x ∈ ·)).card) → IsEvenSet u v (pull XG) := by
          intro XG hXGsub hXGeven x
          have hdisj : Disjoint ((pull XG).filter fun e => u e = x) ((pull XG).filter fun e => v e = x) := by
            rw [Finset.disjoint_left]
            intro e hu hv
            exact hloop e ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
          unfold incCount
          rw [← card_union_of_disjoint hdisj]
          have hbij : (((pull XG).filter fun e => u e = x) ∪ ((pull XG).filter fun e => v e = x)).card =
              (XG.filter (x ∈ ·)).card := by
            refine Finset.card_bij (fun e _ => s(u e, v e)) ?_ ?_ ?_
            · intro e he
              simp only [mem_union, mem_filter, pull, mem_univ, true_and] at he ⊢
              rcases he with ⟨heX, rfl⟩ | ⟨heX, rfl⟩
              · exact ⟨heX, Sym2.mem_mk_left _ _⟩
              · exact ⟨heX, Sym2.mem_mk_right _ _⟩
            · intro e1 _ e2 _ heq
              by_contra hne; exact hpar e1 e2 hne heq
            · intro s hs
              obtain ⟨hsX, hxs⟩ := mem_filter.mp hs
              have hsG : s ∈ G.edgeFinset := hXGsub hsX
              induction s using Sym2.ind with
              | _ a b =>
                obtain ⟨e, he⟩ := G.mem_edgeFinset.mp hsG
                refine ⟨e, ?_, he⟩
                simp only [mem_union, mem_filter, pull, mem_univ, true_and]
                rw [he]
                rcases Sym2.mem_iff.mp hxs with rfl | rfl
                · rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact Or.inl ⟨hsX, h1⟩
                  · exact Or.inr ⟨hsX, h2⟩
                · rcases Sym2.eq_iff.mp he with ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact Or.inr ⟨hsX, h2⟩
                  · exact Or.inl ⟨hsX, h1⟩
          rw [hbij]; exact hXGeven x
        refine ⟨pull SG, pull TG, hpull_even SG hSGsub hSGeven, hpull_even TG hTGsub hTGeven, ?_⟩
        ext e
        simp only [mem_union, pull, mem_filter, mem_univ, true_and, iff_true]
        have heG : s(u e, v e) ∈ G.edgeFinset := G.mem_edgeFinset.mpr ⟨e, rfl⟩
        rw [← hcovG, mem_union] at heG
        exact heG
      -- Determine n ∈ {4, 6, 8}
      have hn_ge4 : 4 ≤ n := by
        let x0 : Fin n := ⟨0, by omega⟩
        have hsub : insert x0 (G.neighborFinset x0) ⊆ Finset.univ := subset_univ _
        have hx0n : x0 ∉ G.neighborFinset x0 := fun h => G.loopless.irrefl x0 ((G.mem_neighborFinset _ _).mp h)
        have hc := card_le_card hsub
        rw [card_insert_of_notMem hx0n, G.card_neighborFinset_eq_degree, hGdeg x0, card_univ, Fintype.card_fin] at hc
        exact hc
      have hn_even : Even n := by
        have hhs := G.sum_degrees_eq_twice_card_edges
        simp only [hGdeg, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hhs
        refine ⟨G.edgeFinset.card - n, ?_⟩
        omega
      have htf_of_ge6 : 6 ≤ n → ∀ a b c : Fin n, G.Adj a b → G.Adj b c → ¬ G.Adj a c := by
        intro hn6 a b c hab hbc hac
        have hab' : a ≠ b := G.ne_of_adj hab
        have hbc' : b ≠ c := G.ne_of_adj hbc
        have hac' : a ≠ c := G.ne_of_adj hac
        let W : Finset (Fin n) := {a, b, c}
        have hWcard : W.card = 3 := by
          rw [card_insert_of_notMem (by simp [hab', hac']), card_pair hbc']
        have hWccard : Wᶜ.card = n - 3 := by rw [card_compl, hWcard, Fintype.card_fin]
        have hcut_le : (cutSet u v W).card = 3 := by
          have h_one : ∀ x ∈ W, ((cutSet u v W).filter fun e => u e = x ∨ v e = x).card = 1 := by
            intro x hxW
            have h3 : (cutSet u v {x}).card = 3 := by rw [← hdeg_eq_cut, hdeg3 x]
            have h2in : ∃ y z : Fin n, y ∈ W ∧ z ∈ W ∧ y ≠ z ∧ G.Adj x y ∧ G.Adj x z := by
              simp only [W, mem_insert, mem_singleton] at hxW
              rcases hxW with rfl | rfl | rfl
              · exact ⟨b, c, by simp [W], by simp [W], hbc', hab, hac⟩
              · exact ⟨a, c, by simp [W], by simp [W], hac', hab.symm, hbc⟩
              · exact ⟨a, b, by simp [W], by simp [W], hab', hac.symm, hbc.symm⟩
            obtain ⟨y, z, hyW, hzW, hyz, hxy, hxz⟩ := h2in
            have hxy_ne : x ≠ y := G.ne_of_adj hxy
            have hxz_ne : x ≠ z := G.ne_of_adj hxz
            obtain ⟨exy, hexy⟩ := hxy
            obtain ⟨exz, hexz⟩ := hxz
            have hxy_in : exy ∈ cutSet u v {x} := by
              simp only [cutSet, mem_filter, mem_univ, true_and, mem_singleton]
              rcases Sym2.eq_iff.mp hexy with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · intro heq; exact hxy_ne (h2.symm.trans (heq.mp h1)).symm
              · intro heq; exact hxy_ne (h1.symm.trans (heq.mpr h2)).symm
            have hxz_in : exz ∈ cutSet u v {x} := by
              simp only [cutSet, mem_filter, mem_univ, true_and, mem_singleton]
              rcases Sym2.eq_iff.mp hexz with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · intro heq; exact hxz_ne (h2.symm.trans (heq.mp h1)).symm
              · intro heq; exact hxz_ne (h1.symm.trans (heq.mpr h2)).symm
            have hne_yz : exy ≠ exz := by
              rintro rfl
              have hs : s(x, y) = s(x, z) := hexy.symm.trans hexz
              rcases Sym2.eq_iff.mp hs with ⟨-, h⟩ | ⟨h, -⟩
              · exact hyz h
              · exact hxz_ne h
            have hW_eq : W = {x, y, z} := by
              symm
              refine Finset.eq_of_subset_of_card_le ?_ ?_
              · intro w hw
                simp only [mem_insert, mem_singleton] at hw
                rcases hw with rfl | rfl | rfl <;> assumption
              · rw [hWcard, card_insert_of_notMem (by simp [hxy_ne, hxz_ne]), card_pair hyz]
            have hfeq : ((cutSet u v W).filter fun e => u e = x ∨ v e = x) =
                (cutSet u v {x} \ {exy, exz}) := by
              ext e
              simp only [cutSet, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton]
              constructor
              · rintro ⟨hcutW, hinc⟩
                refine ⟨?_, ?_⟩
                · rcases hinc with rfl | rfl
                  · intro heq; exact hloop e (heq.mp rfl).symm
                  · intro heq; exact hloop e (heq.mpr rfl)
                · rintro (rfl | rfl)
                  · rcases Sym2.eq_iff.mp hexy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hxW, hyW] at hcutW
                  · rcases Sym2.eq_iff.mp hexz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hxW, hzW] at hcutW
              · rintro ⟨hinc, hne⟩
                push Not at hne
                have hinc' : u e = x ∨ v e = x := by tauto
                refine ⟨?_, hinc'⟩
                by_contra hncut
                have hbothW : u e ∈ W ∧ v e ∈ W := by
                  rcases hinc' with h | h
                  · exact ⟨h ▸ hxW, hncut.mp (h ▸ hxW)⟩
                  · exact ⟨hncut.mpr (h ▸ hxW), h ▸ hxW⟩
                rw [hW_eq] at hbothW
                rcases hinc' with hux | hvx
                · have hv : v e ∈ ({y, z} : Finset (Fin n)) := by
                    rcases mem_insert.mp hbothW.2 with hvx' | h
                    · exact (hloop e (hux.trans hvx'.symm)).elim
                    · exact h
                  rcases mem_insert.mp hv with hvy | hvz
                  · exact hne.1 (by by_contra hne'; exact hpar e exy hne' (by rw [hux, hvy, hexy]))
                  · rw [mem_singleton] at hvz
                    exact hne.2 (by by_contra hne'; exact hpar e exz hne' (by rw [hux, hvz, hexz]))
                · have hu : u e ∈ ({y, z} : Finset (Fin n)) := by
                    rcases mem_insert.mp hbothW.1 with hux' | h
                    · exact (hloop e (hux'.trans hvx.symm)).elim
                    · exact h
                  rcases mem_insert.mp hu with huy | huz
                  · exact hne.1 (by by_contra hne'; exact hpar e exy hne' (by rw [huy, hvx, Sym2.eq_swap, hexy]))
                  · rw [mem_singleton] at huz
                    exact hne.2 (by by_contra hne'; exact hpar e exz hne' (by rw [huz, hvx, Sym2.eq_swap, hexz]))
            rw [hfeq, card_sdiff_of_subset (by intro e he; simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl <;> assumption),
              h3, card_pair hne_yz]
          have hpart : cutSet u v W = W.biUnion fun x => (cutSet u v W).filter fun e => u e = x ∨ v e = x := by
            ext e
            simp only [mem_biUnion, mem_filter]
            constructor
            · intro he
              have hdiff := (mem_filter.mp he).2
              by_cases huW : u e ∈ W
              · exact ⟨u e, huW, he, Or.inl rfl⟩
              · exact ⟨v e, by by_contra hv; exact hdiff (by simp [huW, hv]), he, Or.inr rfl⟩
            · rintro ⟨_, _, he, _⟩; exact he
          have hdisj : Set.PairwiseDisjoint (W : Set (Fin n)) fun x =>
              (cutSet u v W).filter fun e => u e = x ∨ v e = x := by
            intro x hx y hy hxy
            rw [Function.onFun, Finset.disjoint_left]
            intro e he1 he2
            have hdiff := (mem_filter.mp (mem_filter.mp he1).1).2
            rcases (mem_filter.mp he1).2 with h1 | h1 <;> rcases (mem_filter.mp he2).2 with h2 | h2
            · exact hxy (h1.symm.trans h2)
            · exact hdiff (by rw [h1, h2]; exact propext ⟨fun _ => hy, fun _ => hx⟩)
            · exact hdiff (by rw [h2, h1]; exact propext ⟨fun _ => hx, fun _ => hy⟩)
            · exact hxy (h1.symm.trans h2)
          rw [hpart, card_biUnion hdisj, sum_congr rfl h_one, sum_const, smul_eq_mul, hWcard]
        exact hcut3 W (by omega) (by omega) hcut_le
      have hn_cases : n = 4 ∨ n = 6 ∨ n = 8 := by
        obtain ⟨k, hk⟩ := hn_even; omega
      rcases hn_cases with rfl | rfl | rfl
      · exact hG_to_M (cubic_card4 G (Fintype.card_fin 4) hGdeg)
      · exact hG_to_M (cubic_card6_tf G (Fintype.card_fin 6) hGdeg (htf_of_ge6 (by omega)))
      · exact hG_to_M (cubic_card8_tf G (Fintype.card_fin 8) hGdeg (htf_of_ge6 (by omega)))

end FourFlowLeNine

-- Bridge from SimpleGraph.IsBridgeless to Multigraph Bridgeless
private lemma walk_mem_of_no_cut_edges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (e0 : Sym2 V)
    (honly : ∀ x y : V, G.Adj x y → (x ∈ A) ≠ (y ∈ A) → s(x, y) = e0)
    {a b : V} (p : (G.deleteEdges {e0}).Walk a b) (ha : a ∈ A) : b ∈ A := by
  induction p with
  | nil => exact ha
  | @cons x y z hxy _ ih =>
    rw [SimpleGraph.deleteEdges_adj] at hxy
    have hadj : G.Adj x y := hxy.1
    have hne : s(x, y) ≠ e0 := by simpa using hxy.2
    have hy : y ∈ A := by
      by_contra hyA
      exact hne (honly x y hadj (by simp [ha, hyA]))
    exact ih hy

theorem OMA.solution :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H3_R2_H1_R1.H1 := by
  intro V _ _ G _ hcard hbr _ _ _ hnoSTFD ⟨W, hWcut, ⟨u1, hu1W, v1, hv1W, huv1⟩, ⟨u2, hu2W, v2, hv2W, huv2⟩⟩
  exfalso
  -- Build multigraph on V with E = {e : Sym2 V // e ∈ G.edgeFinset}
  let E := {e : Sym2 V // e ∈ G.edgeFinset}
  have hex_ends : ∀ e : E, ∃ a b : V, s(a, b) = e.1 := fun e => by
    induction h : e.1 using Sym2.ind with
    | _ a b => exact ⟨a, b, rfl⟩
  let u : E → V := fun e => Classical.choose (hex_ends e)
  let v : E → V := fun e => Classical.choose (Classical.choose_spec (hex_ends e))
  have huv : ∀ e : E, s(u e, v e) = e.1 := fun e =>
    Classical.choose_spec (Classical.choose_spec (hex_ends e))
  have hne_uv : ∀ e : E, u e ≠ v e := fun e => by
    have hadj : G.Adj (u e) (v e) := by
      have hm := G.mem_edgeFinset.mp e.2
      rw [← huv e] at hm; exact hm
    exact hadj.ne
  -- Show Bridgeless u v
  have hB : FourFlowLeNine.Bridgeless u v := by
    intro A hA1
    obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hA1
    have hcross0 : (u e0 ∈ A) ≠ (v e0 ∈ A) := by
      have hm : e0 ∈ FourFlowLeNine.cutSet u v A := by rw [he0]; simp
      exact (Finset.mem_filter.mp hm).2
    have hnotbr : ¬ G.IsBridge e0.1 := hbr e0.1 (G.mem_edgeFinset.mp e0.2)
    apply hnotbr
    rw [← huv e0]
    rw [SimpleGraph.isBridge_iff]
    intro hreach
    obtain ⟨p⟩ := hreach
    have honly : ∀ x y : V, G.Adj x y → (x ∈ A) ≠ (y ∈ A) → s(x, y) = s(u e0, v e0) := by
      intro x y hxy hdiff
      let e : E := ⟨s(x, y), G.mem_edgeFinset.mpr hxy⟩
      have he_cut : e ∈ FourFlowLeNine.cutSet u v A := by
        simp only [FourFlowLeNine.cutSet, Finset.mem_filter, Finset.mem_univ, true_and]
        have hs : s(u e, v e) = s(x, y) := huv e
        rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hdiff
        · rw [h1, h2]; exact hdiff.symm
      rw [he0, Finset.mem_singleton] at he_cut
      have hval : e.1 = e0.1 := congrArg Subtype.val he_cut
      exact hval.trans (huv e0).symm
    by_cases huA : u e0 ∈ A
    · have hvA : v e0 ∉ A := by tauto
      exact hvA (walk_mem_of_no_cut_edges G A s(u e0, v e0) honly p huA)
    · have hvA : v e0 ∈ A := by tauto
      exact huA (walk_mem_of_no_cut_edges G A s(u e0, v e0) honly p.reverse hvA)
  -- Show (cutSet u v W).card = 3
  have hcutW : (FourFlowLeNine.cutSet u v W).card = 3 := by
    rw [← hWcut]
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      have hdiff := (Finset.mem_filter.mp he).2
      refine Finset.mem_filter.mpr ⟨e.2, ?_⟩
      by_cases huW : u e ∈ W
      · exact ⟨u e, huW, v e, by tauto, (huv e).symm⟩
      · exact ⟨v e, by tauto, u e, huW, (huv e).symm.trans Sym2.eq_swap⟩
    · intro a _ b _ hab; exact Subtype.ext hab
    · intro s hs
      obtain ⟨hsG, a, haW, b, hbW, rfl⟩ := Finset.mem_filter.mp hs
      refine ⟨⟨s(a, b), hsG⟩, ?_, rfl⟩
      simp only [FourFlowLeNine.cutSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hs' := huv ⟨s(a, b), hsG⟩
      rcases Sym2.eq_iff.mp hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2, haW, hbW]
      · simp [h1, h2, haW, hbW]
  -- Both contractions have <= 9 vertices!
  have hWge2 : 2 ≤ W.card := by
    have hsub : {u1, v1} ⊆ W := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub; rw [Finset.card_pair huv1.ne] at this; exact this
  have hWcge2 : 2 ≤ Wᶜ.card := by
    have hsub : {u2, v2} ⊆ Wᶜ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_compl.mpr ‹_›
    have := Finset.card_le_card hsub; rw [Finset.card_pair huv2.ne] at this; exact this
  have hV1_le9 : Fintype.card (Option {x : V // x ∉ W}) ≤ 9 := by
    rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]; omega
  have hV2_le9 : Fintype.card (Option {x : V // x ∈ W}) ≤ 9 := by
    rw [Fintype.card_option, Fintype.card_coe]
    have := Finset.card_add_card_compl W; omega
  have hflow_of_le9 : ∀ {V' E' : Type} [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
      (u' v' : E' → V'), Fintype.card V' ≤ 9 → FourFlowLeNine.Bridgeless u' v' →
      FourFlowLeNine.HasFourFlow u' v' := by
    intro V' E' _ _ _ _ u' v' hle hB'
    let eV := Fintype.equivFin V'
    let eE := Fintype.equivFin E'
    let u'' : Fin (Fintype.card E') → Fin (Fintype.card V') := fun e => eV (u' (eE.symm e))
    let v'' : Fin (Fintype.card E') → Fin (Fintype.card V') := fun e => eV (v' (eE.symm e))
    have hB'' : FourFlowLeNine.Bridgeless u'' v'' :=
      FourFlowLeNine.bridgeless_of_equiv (u' := u'') (v' := v'') eV eE
        (fun e => congrArg eV (congrArg u' (eE.symm_apply_apply e)))
        (fun e => congrArg eV (congrArg v' (eE.symm_apply_apply e))) hB'
    exact FourFlowLeNine.hasFourFlow_of_equiv (u' := u'') (v' := v'') eV eE
      (fun e => congrArg eV (congrArg u' (eE.symm_apply_apply e)))
      (fun e => congrArg eV (congrArg v' (eE.symm_apply_apply e)))
      (FourFlowLeNine.exists_fourFlow_le_nine _ hle _ u'' v'' hB'')
  have h4 : FourFlowLeNine.HasFourFlow u v :=
    FourFlowLeNine.glue_cut3 W hcutW
      (hflow_of_le9 _ _ hV1_le9 (FourFlowLeNine.contract_bridgeless hB W))
      (hflow_of_le9 _ _ hV2_le9 (FourFlowLeNine.contract_bridgeless_in hB W))
  obtain ⟨S, T, hS, hT, hcov⟩ := h4
  let S' : Finset (Sym2 V) := S.image Subtype.val
  let T' : Finset (Sym2 V) := T.image Subtype.val
  have heven_img : ∀ X : Finset E, FourFlowLeNine.IsEvenSet u v X →
      ∀ x : V, Even ((X.image Subtype.val).filter (x ∈ ·)).card := by
    intro X hX x
    have hdisj : Disjoint (X.filter fun e => u e = x) (X.filter fun e => v e = x) := by
      rw [Finset.disjoint_left]
      intro e hu hv
      exact hne_uv e ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
    have hbij : ((X.image Subtype.val).filter (x ∈ ·)).card = FourFlowLeNine.incCount u v X x := by
      unfold FourFlowLeNine.incCount
      rw [← Finset.card_union_of_disjoint hdisj]
      symm
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_union, Finset.mem_filter] at he ⊢
        rcases he with ⟨heX, hux⟩ | ⟨heX, hvx⟩
        · refine ⟨Finset.mem_image_of_mem _ heX, ?_⟩
          rw [← huv e, hux]; exact Sym2.mem_mk_left _ _
        · refine ⟨Finset.mem_image_of_mem _ heX, ?_⟩
          rw [← huv e, hvx]; exact Sym2.mem_mk_right _ _
      · intro a _ b _ hab; exact Subtype.ext hab
      · intro s hs
        obtain ⟨hsX, hxs⟩ := Finset.mem_filter.mp hs
        obtain ⟨e, heX, rfl⟩ := Finset.mem_image.mp hsX
        refine ⟨e, ?_, rfl⟩
        rw [← huv e] at hxs
        rcases Sym2.mem_iff.mp hxs with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heX, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heX, rfl⟩)
    rw [hbij]; exact hX x
  have hSsub : S' ⊆ G.edgeFinset := fun s hs => by
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hs; exact e.2
  have hTsub : T' ⊆ G.edgeFinset := fun s hs => by
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hs; exact e.2
  have hcov' : S' ∪ T' = G.edgeFinset := by
    ext s
    simp only [S', T', Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨e, -, rfl⟩ | ⟨e, -, rfl⟩) <;> exact e.2
    · intro hs
      have hm : (⟨s, hs⟩ : E) ∈ S ∪ T := by rw [hcov]; exact Finset.mem_univ _
      rcases Finset.mem_union.mp hm with h | h
      · exact Or.inl ⟨⟨s, hs⟩, h, rfl⟩
      · exact Or.inr ⟨⟨s, hs⟩, h, rfl⟩
  have hsum3 : (S' ∩ T').card + (S' \ T').card + (T' \ S').card = G.edgeFinset.card := by
    have h1 := Finset.card_sdiff_add_card_inter S' T'
    have h2 := Finset.card_sdiff_add_card_inter T' S'
    have h3 := Finset.card_union_add_card_inter S' T'
    rw [hcov'] at h3
    rw [Finset.inter_comm] at h2
    omega
  apply hnoSTFD
  refine ⟨S', T', ∅, ∅, hSsub, hTsub, Finset.empty_subset _, Finset.empty_subset _,
    heven_img S hS, heven_img T hT,
    fun x => ⟨0, by simp⟩, fun x => ⟨0, by simp⟩, ?_, ?_⟩
  · simp [hcov']
  · simp only [Finset.empty_inter, Finset.card_empty, zero_add]
    have hmin : 3 * min (S' ∩ T').card (min (S' \ T').card (T' \ S').card) ≤ G.edgeFinset.card := by
      have h1 : min (S' ∩ T').card (min (S' \ T').card (T' \ S').card) ≤ (S' ∩ T').card := min_le_left _ _
      have h2 : min (S' ∩ T').card (min (S' \ T').card (T' \ S').card) ≤ (S' \ T').card :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h3 : min (S' ∩ T').card (min (S' \ T').card (T' \ S').card) ≤ (T' \ S').card :=
        (min_le_right _ _).trans (min_le_right _ _)
      omega
    omega
