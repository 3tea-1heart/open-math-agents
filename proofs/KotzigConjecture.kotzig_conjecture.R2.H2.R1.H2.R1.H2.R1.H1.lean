import OMAReductions.R_KotzigConjecture_kotzig_conjecture_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Proof of KotzigConjecture.kotzig_conjecture.R2.H2.R1.H2.R1.H2.R1.H1.
Every tree T on at most 10 vertices has an injective cyclic difference labeling
into Fin (2 * n + 1): n = 0 is vacuous, subcubic trees (1 <= n <= 9) decompose
into 191 canonical binary trees, and trees with a vertex of degree >= 4 decompose
into 128 canonical rooted trees, all with explicit graceful labelings verified
by kernel decide.
-/

namespace KotzigSmallSubcubic

open SimpleGraph Finset

inductive BTree : Type
  | leaf : BTree
  | one : BTree → BTree
  | two : BTree → BTree → BTree
  deriving DecidableEq

def BTree.size : BTree → ℕ
  | .leaf => 1
  | .one t => 1 + t.size
  | .two l r => 1 + l.size + r.size

lemma BTree.size_pos (t : BTree) : 0 < t.size := by
  cases t <;> simp [BTree.size]

def BTree.le : BTree → BTree → Bool
  | a, b =>
    if a.size < b.size then true
    else if b.size < a.size then false
    else match a, b with
      | .leaf, _ => true
      | .one _, .leaf => false
      | .one x, .one y => x.le y
      | .one _, .two _ _ => true
      | .two _ _, .leaf => false
      | .two _ _, .one _ => false
      | .two l1 r1, .two l2 r2 =>
        if l1 == l2 then r1.le r2 else l1.le l2

lemma BTree.le_size {a b : BTree} (h : a.le b = true) : a.size ≤ b.size := by
  unfold BTree.le at h
  by_cases h1 : a.size < b.size
  · omega
  · by_cases h2 : b.size < a.size
    · simp [h1, h2] at h
    · omega

lemma BTree.le_total (a b : BTree) : a.le b = true ∨ b.le a = true := by
  induction a generalizing b with
  | leaf =>
    left
    unfold BTree.le
    by_cases h1 : BTree.leaf.size < b.size
    · simp [h1]
    · have h2 : ¬ b.size < BTree.leaf.size := by have := b.size_pos; simp [BTree.size]; omega
      simp [h1, h2]
  | one x ih =>
    cases b with
    | leaf =>
      right
      unfold BTree.le
      have h1 : BTree.leaf.size < (BTree.one x).size := by have := x.size_pos; simp [BTree.size]; omega
      simp [h1]
    | one y =>
      rcases ih y with h | h
      · left
        unfold BTree.le
        have hsz := BTree.le_size h
        have h2 : ¬ (BTree.one y).size < (BTree.one x).size := by simp [BTree.size]; omega
        by_cases h1 : (BTree.one x).size < (BTree.one y).size
        · simp [h1]
        · simp [h1, h2, h]
      · right
        unfold BTree.le
        have hsz := BTree.le_size h
        have h2 : ¬ (BTree.one x).size < (BTree.one y).size := by simp [BTree.size]; omega
        by_cases h1 : (BTree.one y).size < (BTree.one x).size
        · simp [h1]
        · simp [h1, h2, h]
    | two l r =>
      by_cases h1 : (BTree.one x).size < (BTree.two l r).size
      · left; unfold BTree.le; simp [h1]
      · by_cases h2 : (BTree.two l r).size < (BTree.one x).size
        · right; unfold BTree.le; simp [h2]
        · left; unfold BTree.le; simp [h1, h2]
  | two l1 r1 ihl ihr =>
    cases b with
    | leaf =>
      right; unfold BTree.le
      have h1 : BTree.leaf.size < (BTree.two l1 r1).size := by
        have := l1.size_pos; have := r1.size_pos; simp [BTree.size]; omega
      simp [h1]
    | one y =>
      by_cases h1 : (BTree.two l1 r1).size < (BTree.one y).size
      · left; unfold BTree.le; simp [h1]
      · by_cases h2 : (BTree.one y).size < (BTree.two l1 r1).size
        · right; unfold BTree.le; simp [h2]
        · right; unfold BTree.le; simp [h1, h2]
    | two l2 r2 =>
      by_cases h1 : (BTree.two l1 r1).size < (BTree.two l2 r2).size
      · left; unfold BTree.le; simp [h1]
      · by_cases h2 : (BTree.two l2 r2).size < (BTree.two l1 r1).size
        · right; unfold BTree.le; simp [h2]
        · by_cases hl : l1 = l2
          · subst hl
            rcases ihr r2 with h | h
            · left; unfold BTree.le; simp [h1, h2, h]
            · right; unfold BTree.le; simp [h1, h2, h]
          · rcases ihl l2 with h | h
            · left; unfold BTree.le; simp [h1, h2, hl, h]
            · right; unfold BTree.le; simp [h1, h2, Ne.symm hl, h]

def BTree.canon : BTree → Prop
  | .leaf => True
  | .one t => t.canon
  | .two l r => l.canon ∧ r.canon ∧ l.le r = true

def BTree.allStep (prev : ℕ → List BTree) : ℕ → List BTree
  | 0 => []
  | 1 => [.leaf]
  | 2 => [.one .leaf]
  | n + 3 =>
    (prev (n + 2)).map BTree.one ++
    ((List.range (n + 1)).flatMap fun a =>
      let b := n - a
      if a ≤ b then
        (prev (a + 1)).flatMap fun l =>
          ((prev (b + 1)).filter fun r => l.le r).map fun r => .two l r
      else [])

def BTree.allIter : ℕ → ℕ → List BTree
  | 0, _ => []
  | k + 1, n => BTree.allStep (BTree.allIter k) n

def BTree.all (n : ℕ) : List BTree := BTree.allIter n n

lemma BTree.allIter_eq {k m n : ℕ} (hk : n ≤ k) (hm : n ≤ m) :
    BTree.allIter k n = BTree.allIter m n := by
  induction n using Nat.strong_induction_on generalizing k m with
  | h n ih =>
    cases k with
    | zero =>
      have hn : n = 0 := by omega
      subst hn
      cases m with
      | zero => rfl
      | succ m => rfl
    | succ k =>
      cases m with
      | zero =>
        have hn : n = 0 := by omega
        subst hn; rfl
      | succ m =>
        simp only [BTree.allIter]
        match n with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | d + 3 =>
          simp only [BTree.allStep]
          have h1 : BTree.allIter k (d + 2) = BTree.allIter m (d + 2) :=
            ih (d + 2) (by omega) (by omega) (by omega)
          rw [h1]
          congr 1
          apply List.flatMap_congr
          intro a ha
          have ha' : a < d + 1 := List.mem_range.mp ha
          split_ifs with hab
          · have h2 : BTree.allIter k (a + 1) = BTree.allIter m (a + 1) :=
              ih (a + 1) (by omega) (by omega) (by omega)
            have h3 : BTree.allIter k (d - a + 1) = BTree.allIter m (d - a + 1) :=
              ih (d - a + 1) (by omega) (by omega) (by omega)
            rw [h2, h3]
          · rfl

lemma BTree.mem_all_of_canon (t : BTree) (hc : t.canon) : t ∈ BTree.all t.size := by
  induction t with
  | leaf => decide
  | one c ih =>
    have hc' := ih hc
    have hpos := c.size_pos
    rcases Nat.exists_eq_add_of_le' hpos with ⟨m, hm⟩
    cases m with
    | zero =>
      have hs : c.size = 1 := by omega
      cases c with
      | leaf => decide
      | one x => have := x.size_pos; simp [BTree.size] at hs; omega
      | two l r => have := l.size_pos; have := r.size_pos; simp [BTree.size] at hs; omega
    | succ k =>
      have hs : (BTree.one c).size = k + 3 := by simp [BTree.size]; omega
      rw [BTree.all, hs]
      change BTree.one c ∈ BTree.allStep (BTree.allIter (k + 2)) (k + 3)
      simp only [BTree.allStep]
      apply List.mem_append_left
      rw [List.mem_map]
      refine ⟨c, ?_, rfl⟩
      have hck : k + 2 = c.size := by omega
      rw [hck]
      exact hc'
  | two l r ihl ihr =>
    obtain ⟨hcl, hcr, hle⟩ := hc
    have hl_mem := ihl hcl
    have hr_mem := ihr hcr
    have hl_pos := l.size_pos
    have hr_pos := r.size_pos
    have hsz : l.size ≤ r.size := BTree.le_size hle
    let d := l.size + r.size - 2
    have hn : (BTree.two l r).size = d + 3 := by simp [BTree.size, d]; omega
    rw [BTree.all, hn]
    change BTree.two l r ∈ BTree.allStep (BTree.allIter (d + 2)) (d + 3)
    simp only [BTree.allStep]
    apply List.mem_append_right
    rw [List.mem_flatMap]
    refine ⟨l.size - 1, List.mem_range.mpr (by omega), ?_⟩
    have hab : l.size - 1 ≤ d - (l.size - 1) := by omega
    rw [if_pos hab, List.mem_flatMap]
    refine ⟨l, ?_, ?_⟩
    · have hl1 : l.size - 1 + 1 = l.size := by omega
      rw [hl1, BTree.allIter_eq (by omega) le_rfl]
      exact hl_mem
    · rw [List.mem_map]
      refine ⟨r, List.mem_filter.mpr ⟨?_, hle⟩, rfl⟩
      have hr1 : d - (l.size - 1) + 1 = r.size := by omega
      rw [hr1, BTree.allIter_eq (by omega) le_rfl]
      exact hr_mem

def BTree.edges (off : ℕ) : BTree → List (ℕ × ℕ)
  | .leaf => []
  | .one c => (off, off + 1) :: c.edges (off + 1)
  | .two l r =>
    (off, off + 1) :: (off, off + 1 + l.size) :: (l.edges (off + 1) ++ r.edges (off + 1 + l.size))

lemma BTree.edges_eq_map (t : BTree) (off : ℕ) :
    t.edges off = (t.edges 0).map (fun p => (p.1 + off, p.2 + off)) := by
  induction t generalizing off with
  | leaf => rfl
  | one c ih =>
    simp only [BTree.edges, List.map_cons, zero_add]
    rw [ih (off + 1), ih 1, List.map_map]
    congr 1
    · ext <;> omega
    · apply List.map_congr_left
      intro p _
      simp only [Function.comp_apply, Prod.mk.injEq]
      omega
  | two l r ihl ihr =>
    simp only [BTree.edges, List.map_cons, List.map_append, zero_add]
    rw [ihl (off + 1), ihl 1, ihr (off + 1 + l.size), ihr (1 + l.size), List.map_map, List.map_map]
    congr 1
    · ext <;> omega
    · congr 1
      · ext <;> omega
      · congr 1
        · apply List.map_congr_left; intro p _; simp only [Function.comp_apply, Prod.mk.injEq]; omega
        · apply List.map_congr_left; intro p _; simp only [Function.comp_apply, Prod.mk.injEq]; omega

lemma BTree.edges_bounds (t : BTree) (off : ℕ) (p : ℕ × ℕ) (hp : p ∈ t.edges off) :
    off ≤ p.1 ∧ p.1 < off + t.size ∧ off ≤ p.2 ∧ p.2 < off + t.size ∧ p.1 < p.2 := by
  induction t generalizing off with
  | leaf => simp [BTree.edges] at hp
  | one c ih =>
    simp only [BTree.edges, List.mem_cons] at hp
    rcases hp with rfl | h
    · have := c.size_pos; simp [BTree.size]; omega
    · have := ih (off + 1) h; simp [BTree.size]; omega
  | two l r ihl ihr =>
    simp only [BTree.edges, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | rfl | h | h
    · have := l.size_pos; have := r.size_pos; simp [BTree.size]; omega
    · have := l.size_pos; have := r.size_pos; simp [BTree.size]; omega
    · have := ihl (off + 1) h; simp [BTree.size]; omega
    · have := ihr (off + 1 + l.size) h; simp [BTree.size]; omega

def gracefulTable : BTree → List ℕ
  | .leaf => [0, 1]
  | (.one .leaf) => [0, 2, 1]
  | (.one (.one .leaf)) => [0, 3, 1, 2]
  | (.two .leaf .leaf) => [0, 3, 1, 2]
  | (.one (.one (.one .leaf))) => [0, 4, 1, 3, 2]
  | (.one (.two .leaf .leaf)) => [0, 4, 1, 2, 3]
  | (.two .leaf (.one .leaf)) => [0, 4, 1, 2, 3]
  | (.one (.one (.one (.one .leaf)))) => [0, 5, 1, 4, 2, 3]
  | (.one (.one (.two .leaf .leaf))) => [0, 5, 1, 4, 2, 3]
  | (.one (.two .leaf (.one .leaf))) => [0, 5, 1, 4, 3, 2]
  | (.two .leaf (.one (.one .leaf))) => [0, 5, 1, 2, 4, 3]
  | (.two .leaf (.two .leaf .leaf)) => [0, 5, 1, 2, 3, 4]
  | (.two (.one .leaf) (.one .leaf)) => [0, 5, 1, 4, 3, 2]
  | (.one (.one (.one (.one (.one .leaf))))) => [0, 6, 1, 5, 2, 4, 3]
  | (.one (.one (.one (.two .leaf .leaf)))) => [0, 6, 1, 5, 2, 3, 4]
  | (.one (.one (.two .leaf (.one .leaf)))) => [0, 6, 1, 5, 2, 3, 4]
  | (.one (.two .leaf (.one (.one .leaf)))) => [0, 6, 1, 4, 5, 3, 2]
  | (.one (.two .leaf (.two .leaf .leaf))) => [0, 6, 1, 3, 5, 2, 4]
  | (.one (.two (.one .leaf) (.one .leaf))) => [0, 6, 1, 3, 4, 5, 2]
  | (.two .leaf (.one (.one (.one .leaf)))) => [0, 6, 1, 2, 5, 3, 4]
  | (.two .leaf (.one (.two .leaf .leaf))) => [0, 6, 1, 2, 5, 3, 4]
  | (.two .leaf (.two .leaf (.one .leaf))) => [0, 6, 1, 2, 5, 4, 3]
  | (.two (.one .leaf) (.one (.one .leaf))) => [0, 6, 1, 3, 2, 5, 4]
  | (.two (.one .leaf) (.two .leaf .leaf)) => [1, 4, 2, 3, 0, 5, 6]
  | (.one (.one (.one (.one (.one (.one .leaf)))))) => [0, 7, 1, 6, 2, 5, 3, 4]
  | (.one (.one (.one (.one (.two .leaf .leaf))))) => [0, 7, 1, 6, 2, 5, 3, 4]
  | (.one (.one (.one (.two .leaf (.one .leaf))))) => [0, 7, 1, 6, 2, 5, 4, 3]
  | (.one (.one (.two .leaf (.one (.one .leaf))))) => [0, 7, 1, 6, 2, 3, 5, 4]
  | (.one (.one (.two .leaf (.two .leaf .leaf)))) => [0, 7, 1, 6, 2, 3, 4, 5]
  | (.one (.one (.two (.one .leaf) (.one .leaf)))) => [0, 7, 1, 6, 2, 5, 4, 3]
  | (.one (.two .leaf (.one (.one (.one .leaf))))) => [0, 7, 1, 3, 6, 2, 5, 4]
  | (.one (.two .leaf (.one (.two .leaf .leaf)))) => [0, 7, 1, 6, 5, 2, 3, 4]
  | (.one (.two .leaf (.two .leaf (.one .leaf)))) => [0, 7, 1, 4, 6, 2, 5, 3]
  | (.one (.two (.one .leaf) (.one (.one .leaf)))) => [0, 7, 1, 3, 4, 6, 2, 5]
  | (.one (.two (.one .leaf) (.two .leaf .leaf))) => [1, 4, 6, 2, 3, 0, 5, 7]
  | (.two .leaf (.one (.one (.one (.one .leaf))))) => [0, 7, 1, 2, 6, 3, 5, 4]
  | (.two .leaf (.one (.one (.two .leaf .leaf)))) => [0, 7, 1, 2, 6, 3, 4, 5]
  | (.two .leaf (.one (.two .leaf (.one .leaf)))) => [0, 7, 1, 2, 6, 3, 4, 5]
  | (.two .leaf (.two .leaf (.one (.one .leaf)))) => [0, 7, 1, 2, 5, 6, 4, 3]
  | (.two .leaf (.two .leaf (.two .leaf .leaf))) => [0, 7, 1, 2, 4, 6, 3, 5]
  | (.two .leaf (.two (.one .leaf) (.one .leaf))) => [0, 7, 1, 2, 4, 5, 6, 3]
  | (.two (.one .leaf) (.one (.one (.one .leaf)))) => [0, 7, 1, 4, 2, 6, 5, 3]
  | (.two (.one .leaf) (.one (.two .leaf .leaf))) => [0, 7, 1, 6, 3, 2, 4, 5]
  | (.two (.one .leaf) (.two .leaf (.one .leaf))) => [0, 7, 1, 3, 2, 6, 5, 4]
  | (.two (.one (.one .leaf)) (.one (.one .leaf))) => [0, 7, 1, 6, 4, 3, 2, 5]
  | (.two (.one (.one .leaf)) (.two .leaf .leaf)) => [0, 7, 1, 3, 4, 2, 5, 6]
  | (.two (.two .leaf .leaf) (.two .leaf .leaf)) => [0, 7, 1, 4, 6, 3, 2, 5]
  | (.one (.one (.one (.one (.one (.one (.one .leaf))))))) => [0, 8, 1, 7, 2, 6, 3, 5, 4]
  | (.one (.one (.one (.one (.one (.two .leaf .leaf)))))) => [0, 8, 1, 7, 2, 6, 3, 4, 5]
  | (.one (.one (.one (.one (.two .leaf (.one .leaf)))))) => [0, 8, 1, 7, 2, 6, 3, 4, 5]
  | (.one (.one (.one (.two .leaf (.one (.one .leaf)))))) => [0, 8, 1, 7, 2, 5, 6, 4, 3]
  | (.one (.one (.one (.two .leaf (.two .leaf .leaf))))) => [0, 8, 1, 7, 2, 4, 6, 3, 5]
  | (.one (.one (.one (.two (.one .leaf) (.one .leaf))))) => [0, 8, 1, 7, 2, 4, 5, 6, 3]
  | (.one (.one (.two .leaf (.one (.one (.one .leaf)))))) => [0, 8, 1, 7, 2, 3, 6, 4, 5]
  | (.one (.one (.two .leaf (.one (.two .leaf .leaf))))) => [0, 8, 1, 7, 2, 3, 6, 4, 5]
  | (.one (.one (.two .leaf (.two .leaf (.one .leaf))))) => [0, 8, 1, 7, 2, 3, 6, 5, 4]
  | (.one (.one (.two (.one .leaf) (.one (.one .leaf))))) => [0, 8, 1, 7, 2, 4, 3, 6, 5]
  | (.one (.one (.two (.one .leaf) (.two .leaf .leaf)))) => [1, 2, 6, 0, 8, 3, 7, 4, 5]
  | (.one (.two .leaf (.one (.one (.one (.one .leaf)))))) => [0, 8, 1, 4, 7, 2, 6, 5, 3]
  | (.one (.two .leaf (.one (.one (.two .leaf .leaf))))) => [0, 8, 1, 6, 7, 3, 2, 4, 5]
  | (.one (.two .leaf (.one (.two .leaf (.one .leaf))))) => [0, 8, 1, 3, 7, 2, 6, 5, 4]
  | (.one (.two .leaf (.two .leaf (.one (.one .leaf))))) => [0, 8, 1, 3, 7, 4, 2, 6, 5]
  | (.one (.two .leaf (.two .leaf (.two .leaf .leaf)))) => [0, 8, 1, 4, 7, 5, 2, 3, 6]
  | (.one (.two .leaf (.two (.one .leaf) (.one .leaf)))) => [0, 8, 1, 3, 7, 2, 6, 4, 5]
  | (.one (.two (.one .leaf) (.one (.one (.one .leaf))))) => [0, 8, 1, 6, 2, 7, 4, 3, 5]
  | (.one (.two (.one .leaf) (.one (.two .leaf .leaf)))) => [0, 8, 1, 3, 4, 7, 2, 5, 6]
  | (.one (.two (.one .leaf) (.two .leaf (.one .leaf)))) => [0, 8, 1, 4, 3, 7, 5, 2, 6]
  | (.one (.two (.one (.one .leaf)) (.one (.one .leaf)))) => [0, 8, 1, 4, 3, 5, 7, 2, 6]
  | (.one (.two (.one (.one .leaf)) (.two .leaf .leaf))) => [0, 8, 1, 4, 6, 5, 7, 2, 3]
  | (.one (.two (.two .leaf .leaf) (.two .leaf .leaf))) => [0, 8, 1, 4, 5, 6, 7, 2, 3]
  | (.two .leaf (.one (.one (.one (.one (.one .leaf)))))) => [0, 8, 1, 2, 7, 3, 6, 4, 5]
  | (.two .leaf (.one (.one (.one (.two .leaf .leaf))))) => [0, 8, 1, 2, 7, 3, 6, 4, 5]
  | (.two .leaf (.one (.one (.two .leaf (.one .leaf))))) => [0, 8, 1, 2, 7, 3, 6, 5, 4]
  | (.two .leaf (.one (.two .leaf (.one (.one .leaf))))) => [0, 8, 1, 2, 7, 3, 4, 6, 5]
  | (.two .leaf (.one (.two .leaf (.two .leaf .leaf)))) => [0, 8, 1, 2, 7, 3, 4, 5, 6]
  | (.two .leaf (.one (.two (.one .leaf) (.one .leaf)))) => [0, 8, 1, 2, 7, 3, 6, 5, 4]
  | (.two .leaf (.two .leaf (.one (.one (.one .leaf))))) => [0, 8, 1, 2, 4, 7, 3, 6, 5]
  | (.two .leaf (.two .leaf (.one (.two .leaf .leaf)))) => [0, 8, 1, 2, 7, 6, 3, 4, 5]
  | (.two .leaf (.two .leaf (.two .leaf (.one .leaf)))) => [0, 8, 1, 2, 5, 7, 3, 6, 4]
  | (.two .leaf (.two (.one .leaf) (.one (.one .leaf)))) => [0, 8, 1, 2, 4, 5, 7, 3, 6]
  | (.two .leaf (.two (.one .leaf) (.two .leaf .leaf))) => [0, 8, 2, 1, 6, 3, 5, 4, 7]
  | (.two (.one .leaf) (.one (.one (.one (.one .leaf))))) => [0, 8, 1, 4, 2, 7, 3, 5, 6]
  | (.two (.one .leaf) (.one (.one (.two .leaf .leaf)))) => [0, 8, 1, 5, 2, 7, 4, 3, 6]
  | (.two (.one .leaf) (.one (.two .leaf (.one .leaf)))) => [0, 8, 1, 4, 2, 7, 3, 5, 6]
  | (.two (.one .leaf) (.two .leaf (.one (.one .leaf)))) => [0, 8, 1, 3, 2, 6, 7, 4, 5]
  | (.two (.one .leaf) (.two .leaf (.two .leaf .leaf))) => [0, 8, 2, 4, 1, 5, 6, 3, 7]
  | (.two (.one .leaf) (.two (.one .leaf) (.one .leaf))) => [0, 8, 1, 3, 2, 6, 5, 7, 4]
  | (.two (.one (.one .leaf)) (.one (.one (.one .leaf)))) => [0, 8, 1, 6, 5, 2, 4, 7, 3]
  | (.two (.one (.one .leaf)) (.one (.two .leaf .leaf))) => [0, 8, 1, 5, 3, 2, 7, 4, 6]
  | (.two (.one (.one .leaf)) (.two .leaf (.one .leaf))) => [0, 8, 1, 4, 3, 2, 6, 7, 5]
  | (.two (.two .leaf .leaf) (.one (.one (.one .leaf)))) => [0, 8, 1, 4, 6, 2, 3, 7, 5]
  | (.two (.two .leaf .leaf) (.one (.two .leaf .leaf))) => [0, 8, 1, 3, 5, 2, 7, 4, 6]
  | (.two (.two .leaf .leaf) (.two .leaf (.one .leaf))) => [0, 8, 1, 3, 4, 2, 7, 6, 5]
  | (.one (.one (.one (.one (.one (.one (.one (.one .leaf)))))))) => [0, 9, 1, 8, 2, 7, 3, 6, 4, 5]
  | (.one (.one (.one (.one (.one (.one (.two .leaf .leaf))))))) => [0, 9, 1, 8, 2, 7, 3, 6, 4, 5]
  | (.one (.one (.one (.one (.one (.two .leaf (.one .leaf))))))) => [0, 9, 1, 8, 2, 7, 3, 6, 5, 4]
  | (.one (.one (.one (.one (.two .leaf (.one (.one .leaf))))))) => [0, 9, 1, 8, 2, 7, 3, 4, 6, 5]
  | (.one (.one (.one (.one (.two .leaf (.two .leaf .leaf)))))) => [0, 9, 1, 8, 2, 7, 3, 4, 5, 6]
  | (.one (.one (.one (.one (.two (.one .leaf) (.one .leaf)))))) => [0, 9, 1, 8, 2, 7, 3, 6, 5, 4]
  | (.one (.one (.one (.two .leaf (.one (.one (.one .leaf))))))) => [0, 9, 1, 8, 2, 4, 7, 3, 6, 5]
  | (.one (.one (.one (.two .leaf (.one (.two .leaf .leaf)))))) => [0, 9, 1, 8, 2, 7, 6, 3, 4, 5]
  | (.one (.one (.one (.two .leaf (.two .leaf (.one .leaf)))))) => [0, 9, 1, 8, 2, 5, 7, 3, 6, 4]
  | (.one (.one (.one (.two (.one .leaf) (.one (.one .leaf)))))) => [0, 9, 1, 8, 2, 4, 5, 7, 3, 6]
  | (.one (.one (.one (.two (.one .leaf) (.two .leaf .leaf))))) => [1, 3, 6, 7, 0, 8, 2, 9, 4, 5]
  | (.one (.one (.two .leaf (.one (.one (.one (.one .leaf))))))) => [0, 9, 1, 8, 2, 3, 7, 4, 6, 5]
  | (.one (.one (.two .leaf (.one (.one (.two .leaf .leaf)))))) => [0, 9, 1, 8, 2, 3, 7, 4, 5, 6]
  | (.one (.one (.two .leaf (.one (.two .leaf (.one .leaf)))))) => [0, 9, 1, 8, 2, 3, 7, 4, 5, 6]
  | (.one (.one (.two .leaf (.two .leaf (.one (.one .leaf)))))) => [0, 9, 1, 8, 2, 3, 6, 7, 5, 4]
  | (.one (.one (.two .leaf (.two .leaf (.two .leaf .leaf))))) => [0, 9, 1, 8, 2, 3, 5, 7, 4, 6]
  | (.one (.one (.two .leaf (.two (.one .leaf) (.one .leaf))))) => [0, 9, 1, 8, 2, 3, 5, 6, 7, 4]
  | (.one (.one (.two (.one .leaf) (.one (.one (.one .leaf)))))) => [0, 9, 1, 8, 2, 5, 3, 7, 6, 4]
  | (.one (.one (.two (.one .leaf) (.one (.two .leaf .leaf))))) => [0, 9, 1, 8, 2, 7, 4, 3, 5, 6]
  | (.one (.one (.two (.one .leaf) (.two .leaf (.one .leaf))))) => [0, 9, 1, 8, 2, 4, 3, 7, 6, 5]
  | (.one (.one (.two (.one (.one .leaf)) (.one (.one .leaf))))) => [0, 9, 1, 8, 2, 7, 5, 4, 3, 6]
  | (.one (.one (.two (.one (.one .leaf)) (.two .leaf .leaf)))) => [0, 9, 1, 8, 2, 4, 5, 3, 6, 7]
  | (.one (.one (.two (.two .leaf .leaf) (.two .leaf .leaf)))) => [0, 9, 1, 8, 2, 5, 7, 4, 3, 6]
  | (.one (.two .leaf (.one (.one (.one (.one (.one .leaf))))))) => [0, 9, 1, 4, 8, 2, 7, 3, 5, 6]
  | (.one (.two .leaf (.one (.one (.one (.two .leaf .leaf)))))) => [0, 9, 1, 5, 8, 2, 7, 4, 3, 6]
  | (.one (.two .leaf (.one (.one (.two .leaf (.one .leaf)))))) => [0, 9, 1, 4, 8, 2, 7, 3, 5, 6]
  | (.one (.two .leaf (.one (.two .leaf (.one (.one .leaf)))))) => [0, 9, 1, 3, 8, 2, 6, 7, 4, 5]
  | (.one (.two .leaf (.one (.two .leaf (.two .leaf .leaf))))) => [0, 9, 1, 8, 7, 2, 4, 6, 3, 5]
  | (.one (.two .leaf (.one (.two (.one .leaf) (.one .leaf))))) => [0, 9, 1, 3, 8, 2, 6, 5, 7, 4]
  | (.one (.two .leaf (.two .leaf (.one (.one (.one .leaf)))))) => [0, 9, 1, 4, 8, 2, 3, 7, 5, 6]
  | (.one (.two .leaf (.two .leaf (.one (.two .leaf .leaf))))) => [0, 9, 1, 4, 8, 2, 3, 7, 5, 6]
  | (.one (.two .leaf (.two .leaf (.two .leaf (.one .leaf))))) => [0, 9, 1, 3, 8, 4, 2, 5, 7, 6]
  | (.one (.two .leaf (.two (.one .leaf) (.one (.one .leaf))))) => [0, 9, 1, 4, 8, 3, 5, 2, 6, 7]
  | (.one (.two .leaf (.two (.one .leaf) (.two .leaf .leaf)))) => [0, 9, 1, 3, 8, 5, 4, 2, 6, 7]
  | (.one (.two (.one .leaf) (.one (.one (.one (.one .leaf)))))) => [0, 9, 1, 6, 5, 8, 2, 4, 7, 3]
  | (.one (.two (.one .leaf) (.one (.one (.two .leaf .leaf))))) => [0, 9, 1, 5, 3, 8, 2, 7, 4, 6]
  | (.one (.two (.one .leaf) (.one (.two .leaf (.one .leaf))))) => [0, 9, 1, 4, 3, 8, 2, 6, 7, 5]
  | (.one (.two (.one .leaf) (.two .leaf (.one (.one .leaf))))) => [0, 9, 1, 4, 5, 8, 6, 2, 7, 3]
  | (.one (.two (.one .leaf) (.two .leaf (.two .leaf .leaf)))) => [0, 9, 1, 3, 4, 8, 5, 2, 6, 7]
  | (.one (.two (.one .leaf) (.two (.one .leaf) (.one .leaf)))) => [0, 9, 1, 3, 6, 8, 2, 7, 4, 5]
  | (.one (.two (.one (.one .leaf)) (.one (.one (.one .leaf))))) => [0, 9, 1, 4, 6, 5, 8, 2, 7, 3]
  | (.one (.two (.one (.one .leaf)) (.one (.two .leaf .leaf)))) => [0, 9, 1, 4, 3, 5, 8, 2, 6, 7]
  | (.one (.two (.one (.one .leaf)) (.two .leaf (.one .leaf)))) => [0, 9, 1, 3, 6, 5, 8, 4, 2, 7]
  | (.one (.two (.two .leaf .leaf) (.one (.one (.one .leaf))))) => [0, 9, 1, 4, 5, 6, 8, 2, 7, 3]
  | (.one (.two (.two .leaf .leaf) (.one (.two .leaf .leaf)))) => [0, 9, 1, 8, 2, 3, 5, 4, 6, 7]
  | (.one (.two (.two .leaf .leaf) (.two .leaf (.one .leaf)))) => [0, 9, 1, 4, 5, 6, 8, 2, 3, 7]
  | (.two .leaf (.one (.one (.one (.one (.one (.one .leaf))))))) => [0, 9, 1, 2, 8, 3, 7, 4, 6, 5]
  | (.two .leaf (.one (.one (.one (.one (.two .leaf .leaf)))))) => [0, 9, 1, 2, 8, 3, 7, 4, 5, 6]
  | (.two .leaf (.one (.one (.one (.two .leaf (.one .leaf)))))) => [0, 9, 1, 2, 8, 3, 7, 4, 5, 6]
  | (.two .leaf (.one (.one (.two .leaf (.one (.one .leaf)))))) => [0, 9, 1, 2, 8, 3, 6, 7, 5, 4]
  | (.two .leaf (.one (.one (.two .leaf (.two .leaf .leaf))))) => [0, 9, 1, 2, 8, 3, 5, 7, 4, 6]
  | (.two .leaf (.one (.one (.two (.one .leaf) (.one .leaf))))) => [0, 9, 1, 2, 8, 3, 5, 6, 7, 4]
  | (.two .leaf (.one (.two .leaf (.one (.one (.one .leaf)))))) => [0, 9, 1, 2, 8, 3, 4, 7, 5, 6]
  | (.two .leaf (.one (.two .leaf (.one (.two .leaf .leaf))))) => [0, 9, 1, 2, 8, 3, 4, 7, 5, 6]
  | (.two .leaf (.one (.two .leaf (.two .leaf (.one .leaf))))) => [0, 9, 1, 2, 8, 3, 4, 7, 6, 5]
  | (.two .leaf (.one (.two (.one .leaf) (.one (.one .leaf))))) => [0, 9, 1, 2, 8, 3, 5, 4, 7, 6]
  | (.two .leaf (.one (.two (.one .leaf) (.two .leaf .leaf)))) => [0, 9, 2, 1, 7, 3, 8, 4, 5, 6]
  | (.two .leaf (.two .leaf (.one (.one (.one (.one .leaf)))))) => [0, 9, 1, 2, 5, 8, 3, 7, 6, 4]
  | (.two .leaf (.two .leaf (.one (.one (.two .leaf .leaf))))) => [0, 9, 1, 2, 7, 8, 4, 3, 5, 6]
  | (.two .leaf (.two .leaf (.one (.two .leaf (.one .leaf))))) => [0, 9, 1, 2, 4, 8, 3, 7, 6, 5]
  | (.two .leaf (.two .leaf (.two .leaf (.one (.one .leaf))))) => [0, 9, 1, 2, 4, 8, 5, 3, 7, 6]
  | (.two .leaf (.two .leaf (.two .leaf (.two .leaf .leaf)))) => [0, 9, 1, 2, 5, 8, 6, 3, 4, 7]
  | (.two .leaf (.two .leaf (.two (.one .leaf) (.one .leaf)))) => [0, 9, 1, 2, 4, 8, 3, 7, 5, 6]
  | (.two .leaf (.two (.one .leaf) (.one (.one (.one .leaf))))) => [0, 9, 1, 2, 7, 3, 8, 5, 4, 6]
  | (.two .leaf (.two (.one .leaf) (.one (.two .leaf .leaf)))) => [0, 9, 1, 2, 4, 5, 8, 3, 6, 7]
  | (.two .leaf (.two (.one .leaf) (.two .leaf (.one .leaf)))) => [0, 9, 1, 2, 5, 4, 8, 6, 3, 7]
  | (.two .leaf (.two (.one (.one .leaf)) (.one (.one .leaf)))) => [0, 9, 1, 2, 5, 4, 6, 8, 3, 7]
  | (.two .leaf (.two (.one (.one .leaf)) (.two .leaf .leaf))) => [0, 9, 1, 2, 5, 7, 6, 8, 3, 4]
  | (.two .leaf (.two (.two .leaf .leaf) (.two .leaf .leaf))) => [0, 9, 1, 2, 5, 6, 7, 8, 3, 4]
  | (.two (.one .leaf) (.one (.one (.one (.one (.one .leaf)))))) => [0, 9, 1, 4, 2, 8, 3, 7, 5, 6]
  | (.two (.one .leaf) (.one (.one (.one (.two .leaf .leaf))))) => [0, 9, 1, 4, 2, 8, 3, 7, 5, 6]
  | (.two (.one .leaf) (.one (.one (.two .leaf (.one .leaf))))) => [0, 9, 1, 4, 2, 8, 3, 5, 7, 6]
  | (.two (.one .leaf) (.one (.two .leaf (.one (.one .leaf))))) => [0, 9, 1, 5, 2, 8, 3, 6, 7, 4]
  | (.two (.one .leaf) (.one (.two .leaf (.two .leaf .leaf)))) => [0, 9, 1, 8, 3, 2, 6, 7, 4, 5]
  | (.two (.one .leaf) (.one (.two (.one .leaf) (.one .leaf)))) => [0, 9, 1, 4, 2, 8, 3, 7, 6, 5]
  | (.two (.one .leaf) (.two .leaf (.one (.one (.one .leaf))))) => [0, 9, 1, 4, 2, 8, 7, 3, 5, 6]
  | (.two (.one .leaf) (.two .leaf (.one (.two .leaf .leaf)))) => [0, 9, 1, 5, 2, 8, 7, 4, 3, 6]
  | (.two (.one .leaf) (.two .leaf (.two .leaf (.one .leaf)))) => [0, 9, 1, 3, 2, 7, 8, 4, 5, 6]
  | (.two (.one .leaf) (.two (.one .leaf) (.one (.one .leaf)))) => [0, 9, 1, 4, 2, 6, 7, 8, 3, 5]
  | (.two (.one .leaf) (.two (.one .leaf) (.two .leaf .leaf))) => [0, 9, 1, 3, 2, 7, 6, 8, 4, 5]
  | (.two (.one (.one .leaf)) (.one (.one (.one (.one .leaf))))) => [0, 9, 1, 6, 3, 2, 8, 4, 5, 7]
  | (.two (.one (.one .leaf)) (.one (.one (.two .leaf .leaf)))) => [0, 9, 1, 5, 7, 2, 8, 3, 4, 6]
  | (.two (.one (.one .leaf)) (.one (.two .leaf (.one .leaf)))) => [0, 9, 1, 4, 5, 2, 8, 6, 3, 7]
  | (.two (.one (.one .leaf)) (.two .leaf (.one (.one .leaf)))) => [0, 9, 1, 3, 6, 2, 7, 8, 4, 5]
  | (.two (.one (.one .leaf)) (.two .leaf (.two .leaf .leaf))) => [0, 9, 1, 5, 3, 2, 8, 7, 4, 6]
  | (.two (.one (.one .leaf)) (.two (.one .leaf) (.one .leaf))) => [0, 9, 1, 4, 5, 2, 7, 3, 8, 6]
  | (.two (.two .leaf .leaf) (.one (.one (.one (.one .leaf))))) => [0, 9, 1, 4, 6, 2, 8, 7, 3, 5]
  | (.two (.two .leaf .leaf) (.one (.one (.two .leaf .leaf)))) => [0, 9, 1, 3, 6, 2, 8, 4, 5, 7]
  | (.two (.two .leaf .leaf) (.one (.two .leaf (.one .leaf)))) => [0, 9, 1, 4, 5, 2, 8, 3, 6, 7]
  | (.two (.two .leaf .leaf) (.two .leaf (.one (.one .leaf)))) => [0, 9, 1, 4, 6, 2, 8, 3, 7, 5]
  | (.two (.two .leaf .leaf) (.two .leaf (.two .leaf .leaf))) => [0, 9, 1, 3, 5, 2, 8, 7, 4, 6]
  | (.two (.two .leaf .leaf) (.two (.one .leaf) (.one .leaf))) => [0, 9, 1, 4, 8, 3, 5, 6, 7, 2]
  | (.two (.one (.one (.one .leaf))) (.one (.one (.one .leaf)))) => [0, 9, 1, 4, 6, 5, 2, 8, 3, 7]
  | (.two (.one (.one (.one .leaf))) (.one (.two .leaf .leaf))) => [0, 9, 1, 5, 4, 7, 2, 8, 3, 6]
  | (.two (.one (.one (.one .leaf))) (.two .leaf (.one .leaf))) => [0, 9, 1, 3, 6, 5, 2, 7, 8, 4]
  | (.two (.one (.two .leaf .leaf)) (.one (.two .leaf .leaf))) => [0, 9, 1, 8, 4, 6, 3, 2, 5, 7]
  | (.two (.one (.two .leaf .leaf)) (.two .leaf (.one .leaf))) => [0, 9, 1, 4, 5, 6, 2, 8, 7, 3]
  | (.two (.two .leaf (.one .leaf)) (.two .leaf (.one .leaf))) => [0, 9, 1, 3, 5, 6, 2, 8, 7, 4]
  | _ => []

def nodupNat : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && nodupNat xs

lemma nodup_of_nodupNat {l : List ℕ} (h : nodupNat l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩

def absDiff (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b

def checkGraceful (bt : BTree) : Bool :=
  let L := gracefulTable bt
  let n := bt.size
  let es := (0, 1) :: bt.edges 1
  (L.length == n + 1) &&
  L.all (fun x => decide (x < n + 1)) &&
  nodupNat L &&
  nodupNat (es.map fun p => absDiff (L.getD p.1 0) (L.getD p.2 0))

private theorem all_graceful :
    (List.range' 1 9).all (fun n => (BTree.all n).all checkGraceful) = true := by
  decide

private lemma checkGraceful_of_canon {bt : BTree} (hc : bt.canon)
    (h1 : 1 ≤ bt.size) (h9 : bt.size ≤ 9) : checkGraceful bt = true := by
  have hall := all_graceful
  rw [List.all_eq_true] at hall
  have hmem_n : bt.size ∈ List.range' 1 9 := List.mem_range'.mpr ⟨bt.size - 1, by omega, by omega⟩
  have hbt := hall bt.size hmem_n
  rw [List.all_eq_true] at hbt
  exact hbt bt (bt.mem_all_of_canon hc)

private lemma fin_sub_val_cases {n : ℕ} (a b : Fin (2 * n + 1)) (ha : a.val ≤ n) (hb : b.val ≤ n)
    (hne : a.val ≠ b.val) :
    (a.val < b.val ∧ (b - a).val = b.val - a.val ∧ (b - a).val ≤ n) ∨
    (b.val < a.val ∧ (b - a).val = (2 * n + 1) - (a.val - b.val) ∧ n < (b - a).val) := by
  have hsub : (b - a).val = (2 * n + 1 - a.val + b.val) % (2 * n + 1) := Fin.val_sub b a
  by_cases hlt : a.val < b.val
  · left
    have hval : (b - a).val = b.val - a.val := by
      rw [hsub]
      have : 2 * n + 1 - a.val + b.val = (b.val - a.val) + (2 * n + 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hlt, hval, by omega⟩
  · right
    have hgt : b.val < a.val := by omega
    have hval : (b - a).val = (2 * n + 1) - (a.val - b.val) := by
      rw [hsub, Nat.mod_eq_of_lt (by omega)]; omega
    exact ⟨hgt, hval, by omega⟩

private lemma labeling_of_checkGraceful (bt : BTree) (hchk : checkGraceful bt = true) :
    ∃ e : Fin (bt.size + 1) ↪ Fin (2 * bt.size + 1),
      ∀ i₁ j₁ i₂ j₂ : Fin (bt.size + 1),
        ((i₁.val, j₁.val) ∈ (0, 1) :: bt.edges 1 ∨ (j₁.val, i₁.val) ∈ (0, 1) :: bt.edges 1) →
        ((i₂.val, j₂.val) ∈ (0, 1) :: bt.edges 1 ∨ (j₂.val, i₂.val) ∈ (0, 1) :: bt.edges 1) →
        e j₁ - e i₁ = e j₂ - e i₂ → i₁ = i₂ ∧ j₁ = j₂ := by
  unfold checkGraceful at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hlen, hlt⟩, hndL⟩, hndD⟩ := hchk
  have hL_nodup : (gracefulTable bt).Nodup := nodup_of_nodupNat hndL
  have hD_nodup : (((0, 1) :: bt.edges 1).map fun p =>
      absDiff ((gracefulTable bt).getD p.1 0) ((gracefulTable bt).getD p.2 0)).Nodup :=
    nodup_of_nodupNat hndD
  have hget : ∀ i : Fin (bt.size + 1),
      (gracefulTable bt).getD i.val 0 = (gracefulTable bt)[i.val]'(by omega) := fun i => by
    simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i.val < (gracefulTable bt).length by omega)]
  have hbound : ∀ i : Fin (bt.size + 1), (gracefulTable bt).getD i.val 0 < bt.size + 1 := fun i => by
    rw [hget i]
    exact hlt _ (List.getElem_mem _)
  have hinj : Function.Injective (fun i : Fin (bt.size + 1) => (gracefulTable bt).getD i.val 0) := by
    intro i j hij
    dsimp only at hij
    rw [hget i, hget j] at hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp hij)
  let e : Fin (bt.size + 1) ↪ Fin (2 * bt.size + 1) :=
    ⟨fun i => ⟨(gracefulTable bt).getD i.val 0, by have := hbound i; omega⟩, fun i j hij =>
      hinj (congrArg Fin.val hij)⟩
  refine ⟨e, fun i₁ j₁ i₂ j₂ h1 h2 heq => ?_⟩
  have hlt_es : ∀ p ∈ (0, 1) :: bt.edges 1, p.1 < p.2 := by
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | h
    · decide
    · exact (bt.edges_bounds 1 p h).2.2.2.2
  have hne1 : i₁ ≠ j₁ := by
    rintro rfl
    rcases h1 with h | h <;> exact Nat.lt_irrefl _ (hlt_es _ h)
  have hne2 : i₂ ≠ j₂ := by
    rintro rfl
    rcases h2 with h | h <;> exact Nat.lt_irrefl _ (hlt_es _ h)
  have hvne1 : (e i₁).val ≠ (e j₁).val := fun h => hne1 (e.injective (Fin.ext h))
  have hvne2 : (e i₂).val ≠ (e j₂).val := fun h => hne2 (e.injective (Fin.ext h))
  have hc1 := fin_sub_val_cases (e i₁) (e j₁) (Nat.lt_succ_iff.mp (hbound i₁))
    (Nat.lt_succ_iff.mp (hbound j₁)) hvne1
  have hc2 := fin_sub_val_cases (e i₂) (e j₂) (Nat.lt_succ_iff.mp (hbound i₂))
    (Nat.lt_succ_iff.mp (hbound j₂)) hvne2
  have hval : (e j₁ - e i₁).val = (e j₂ - e i₂).val := congrArg Fin.val heq
  have hdiff_eq : absDiff ((gracefulTable bt).getD i₁.val 0) ((gracefulTable bt).getD j₁.val 0) =
      absDiff ((gracefulTable bt).getD i₂.val 0) ((gracefulTable bt).getD j₂.val 0) ∧
      ((e i₁).val < (e j₁).val ↔ (e i₂).val < (e j₂).val) := by
    rcases hc1 with ⟨h1l, h1v, h1le⟩ | ⟨h1g, h1v, h1gt⟩ <;>
    rcases hc2 with ⟨h2l, h2v, h2le⟩ | ⟨h2g, h2v, h2gt⟩
    · refine ⟨?_, ⟨fun _ => h2l, fun _ => h1l⟩⟩
      change absDiff (e i₁).val (e j₁).val = absDiff (e i₂).val (e j₂).val
      unfold absDiff
      rw [if_pos (Nat.le_of_lt h1l), if_pos (Nat.le_of_lt h2l)]
      omega
    · omega
    · omega
    · refine ⟨?_, ⟨fun h => by omega, fun h => by omega⟩⟩
      change absDiff (e i₁).val (e j₁).val = absDiff (e i₂).val (e j₂).val
      unfold absDiff
      rw [if_neg (Nat.not_le.mpr h1g), if_neg (Nat.not_le.mpr h2g)]
      omega
  have habs_comm : ∀ a b, absDiff a b = absDiff b a := fun a b => by
    unfold absDiff; split_ifs <;> omega
  let p1 : ℕ × ℕ := if (i₁.val, j₁.val) ∈ (0, 1) :: bt.edges 1 then (i₁.val, j₁.val) else (j₁.val, i₁.val)
  let p2 : ℕ × ℕ := if (i₂.val, j₂.val) ∈ (0, 1) :: bt.edges 1 then (i₂.val, j₂.val) else (j₂.val, i₂.val)
  have hp1 : p1 ∈ (0, 1) :: bt.edges 1 := by
    dsimp [p1]; split_ifs with h
    · exact h
    · exact h1.resolve_left h
  have hp2 : p2 ∈ (0, 1) :: bt.edges 1 := by
    dsimp [p2]; split_ifs with h
    · exact h
    · exact h2.resolve_left h
  have hp_diff : absDiff ((gracefulTable bt).getD p1.1 0) ((gracefulTable bt).getD p1.2 0) =
      absDiff ((gracefulTable bt).getD p2.1 0) ((gracefulTable bt).getD p2.2 0) := by
    have h1d : absDiff ((gracefulTable bt).getD p1.1 0) ((gracefulTable bt).getD p1.2 0) =
        absDiff ((gracefulTable bt).getD i₁.val 0) ((gracefulTable bt).getD j₁.val 0) := by
      dsimp [p1]; split_ifs
      · rfl
      · exact habs_comm _ _
    have h2d : absDiff ((gracefulTable bt).getD p2.1 0) ((gracefulTable bt).getD p2.2 0) =
        absDiff ((gracefulTable bt).getD i₂.val 0) ((gracefulTable bt).getD j₂.val 0) := by
      dsimp [p2]; split_ifs
      · rfl
      · exact habs_comm _ _
    rw [h1d, h2d, hdiff_eq.1]
  have hp_eq : p1 = p2 := (List.nodup_map_iff_inj_on hD_nodup.of_map).mp hD_nodup p1 hp1 p2 hp2 hp_diff
  have hpair : (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂) := by
    dsimp [p1, p2] at hp_eq
    split_ifs at hp_eq with ha hb hc
    · left; exact ⟨Fin.ext (congrArg Prod.fst hp_eq), Fin.ext (congrArg Prod.snd hp_eq)⟩
    · right; exact ⟨Fin.ext (congrArg Prod.fst hp_eq), Fin.ext (congrArg Prod.snd hp_eq)⟩
    · right; exact ⟨Fin.ext (congrArg Prod.snd hp_eq), Fin.ext (congrArg Prod.fst hp_eq)⟩
    · left; exact ⟨Fin.ext (congrArg Prod.snd hp_eq), Fin.ext (congrArg Prod.fst hp_eq)⟩
  rcases hpair with h | ⟨rfl, rfl⟩
  · exact h
  · have hlt_iff := hdiff_eq.2
    omega

private lemma induce_isAcyclic_subset {V : Type*} (T : SimpleGraph V) {s1 s : Set V}
    (hsub : s1 ⊆ s) (hA : (T.induce s).IsAcyclic) : (T.induce s1).IsAcyclic := by
  intro v c hc
  exact hA (c.map (SimpleGraph.induceHomOfLE T hsub).toHom)
    (hc.map (SimpleGraph.induceHomOfLE T hsub).injective)

private lemma mem_edges_shift {bt : BTree} {off a b : ℕ} :
    (a + off, b + off) ∈ bt.edges off ↔ (a, b) ∈ bt.edges 0 := by
  rw [bt.edges_eq_map off, List.mem_map]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, heq⟩
    simp only [Prod.mk.injEq] at heq
    have hx : x = a := by omega
    have hy : y = b := by omega
    rwa [← hx, ← hy]
  · intro h
    exact ⟨(a, b), h, rfl⟩

private lemma combine_two {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    {S S1 S2 : Finset V} {u c1 c2 : V}
    (hu : u ∈ S) (hpart : S1 ∪ S2 = S.erase u) (hdisj : Disjoint S1 S2)
    (hno_cross : ∀ x ∈ S1, ∀ y ∈ S2, ¬ T.Adj x y)
    (hN_eq : ∀ x ∈ S, T.Adj u x ↔ x = c1 ∨ x = c2)
    {bt1 bt2 : BTree} (hcanon1 : bt1.canon) (hcanon2 : bt2.canon) (hle : bt1.le bt2 = true)
    (φ1 : Fin bt1.size ≃ {v : V // v ∈ S1}) (φ2 : Fin bt2.size ≃ {v : V // v ∈ S2})
    (hsz1 : bt1.size = S1.card) (hsz2 : bt2.size = S2.card)
    (hroot1 : (φ1 ⟨0, bt1.size_pos⟩).1 = c1) (hroot2 : (φ2 ⟨0, bt2.size_pos⟩).1 = c2)
    (hadj1 : ∀ i j : Fin bt1.size,
      T.Adj (φ1 i).1 (φ1 j).1 ↔ (i.val, j.val) ∈ bt1.edges 0 ∨ (j.val, i.val) ∈ bt1.edges 0)
    (hadj2 : ∀ i j : Fin bt2.size,
      T.Adj (φ2 i).1 (φ2 j).1 ↔ (i.val, j.val) ∈ bt2.edges 0 ∨ (j.val, i.val) ∈ bt2.edges 0) :
    ∃ (bt : BTree) (φ : Fin bt.size ≃ {v : V // v ∈ S}),
      bt.canon ∧ bt.size = S.card ∧
      (φ ⟨0, bt.size_pos⟩).1 = u ∧
      ∀ i j : Fin bt.size,
        T.Adj (φ i).1 (φ j).1 ↔ (i.val, j.val) ∈ bt.edges 0 ∨ (j.val, i.val) ∈ bt.edges 0 := by
  have hS1sub : ∀ x ∈ S1, x ∈ S := fun x hx =>
    Finset.mem_of_mem_erase (hpart ▸ Finset.mem_union_left S2 hx)
  have hS2sub : ∀ x ∈ S2, x ∈ S := fun x hx =>
    Finset.mem_of_mem_erase (hpart ▸ Finset.mem_union_right S1 hx)
  have hu_not_S1 : u ∉ S1 := fun h => (Finset.mem_erase.mp (hpart ▸ Finset.mem_union_left S2 h)).1 rfl
  have hu_not_S2 : u ∉ S2 := fun h => (Finset.mem_erase.mp (hpart ▸ Finset.mem_union_right S1 h)).1 rfl
  let bt := BTree.two bt1 bt2
  have hbt_sz : bt.size = 1 + bt1.size + bt2.size := rfl
  have hcardS : bt.size = S.card := by
    have h1 : (S1 ∪ S2).card = S1.card + S2.card := Finset.card_union_of_disjoint hdisj
    have h2 : (S.erase u).card + 1 = S.card := Finset.card_erase_add_one hu
    rw [hpart] at h1
    omega
  let toFun : Fin bt.size → {v : V // v ∈ S} := fun i =>
    if h0 : i.val = 0 then ⟨u, hu⟩
    else if h1 : i.val < 1 + bt1.size then
      let x := φ1 ⟨i.val - 1, by omega⟩
      ⟨x.1, hS1sub x.1 x.2⟩
    else
      let x := φ2 ⟨i.val - (1 + bt1.size), by have := i.isLt; omega⟩
      ⟨x.1, hS2sub x.1 x.2⟩
  let invFun : {v : V // v ∈ S} → Fin bt.size := fun v =>
    if hv : v.1 = u then ⟨0, bt.size_pos⟩
    else if hv1 : v.1 ∈ S1 then
      ⟨(φ1.symm ⟨v.1, hv1⟩).val + 1, by have := (φ1.symm ⟨v.1, hv1⟩).isLt; omega⟩
    else
      have hv2 : v.1 ∈ S2 := by
        have hm : v.1 ∈ S1 ∪ S2 := hpart.symm ▸ Finset.mem_erase.mpr ⟨hv, v.2⟩
        exact (Finset.mem_union.mp hm).resolve_left hv1
      ⟨(φ2.symm ⟨v.1, hv2⟩).val + (1 + bt1.size), by have := (φ2.symm ⟨v.1, hv2⟩).isLt; omega⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro i
    by_cases h0 : i.val = 0
    · dsimp only [toFun, invFun]
      rw [dif_pos h0, dif_pos rfl]
      exact Fin.ext h0.symm
    · by_cases h1 : i.val < 1 + bt1.size
      · dsimp only [toFun, invFun]
        rw [dif_neg h0, dif_pos h1]
        have hmem : (φ1 ⟨i.val - 1, by omega⟩).1 ∈ S1 := (φ1 _).2
        have hne : (φ1 ⟨i.val - 1, by omega⟩).1 ≠ u := fun h => hu_not_S1 (h ▸ hmem)
        rw [dif_neg hne, dif_pos hmem]
        simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
        exact Fin.ext (by dsimp; try omega)
      · dsimp only [toFun, invFun]
        rw [dif_neg h0, dif_neg h1]
        have hmem2 : (φ2 ⟨i.val - (1 + bt1.size), by have := i.isLt; omega⟩).1 ∈ S2 := (φ2 _).2
        have hne : (φ2 ⟨i.val - (1 + bt1.size), by have := i.isLt; omega⟩).1 ≠ u :=
          fun h => hu_not_S2 (h ▸ hmem2)
        have hnot1 : (φ2 ⟨i.val - (1 + bt1.size), by have := i.isLt; omega⟩).1 ∉ S1 :=
          Finset.disjoint_right.mp hdisj hmem2
        rw [dif_neg hne, dif_neg hnot1]
        simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
        exact Fin.ext (by dsimp; try omega)
  have hright : Function.RightInverse invFun toFun := by
    intro v
    by_cases hv : v.1 = u
    · dsimp only [toFun, invFun]
      rw [dif_pos hv, dif_pos rfl]
      exact Subtype.ext hv.symm
    · by_cases hv1 : v.1 ∈ S1
      · dsimp only [toFun, invFun]
        rw [dif_neg hv, dif_pos hv1]
        have hne0 : ¬ (φ1.symm ⟨v.1, hv1⟩).val + 1 = 0 := by omega
        have hlt1 : (φ1.symm ⟨v.1, hv1⟩).val + 1 < 1 + bt1.size := by
          have := (φ1.symm ⟨v.1, hv1⟩).isLt; omega
        rw [dif_neg hne0, dif_pos hlt1]
        apply Subtype.ext
        have : (⟨(φ1.symm ⟨v.1, hv1⟩).val + 1 - 1, by omega⟩ : Fin bt1.size) = φ1.symm ⟨v.1, hv1⟩ :=
          Fin.ext (by dsimp; try omega)
        simp only [this, Equiv.apply_symm_apply]
      · have hv2 : v.1 ∈ S2 :=
          (Finset.mem_union.mp (hpart.symm ▸ Finset.mem_erase.mpr ⟨hv, v.2⟩)).resolve_left hv1
        dsimp only [toFun, invFun]
        rw [dif_neg hv, dif_neg hv1]
        have hne0 : ¬ (φ2.symm ⟨v.1, hv2⟩).val + (1 + bt1.size) = 0 := by omega
        have hnot1 : ¬ (φ2.symm ⟨v.1, hv2⟩).val + (1 + bt1.size) < 1 + bt1.size := by omega
        rw [dif_neg hne0, dif_neg hnot1]
        apply Subtype.ext
        have : (⟨(φ2.symm ⟨v.1, hv2⟩).val + (1 + bt1.size) - (1 + bt1.size), by omega⟩ : Fin bt2.size) =
            φ2.symm ⟨v.1, hv2⟩ := Fin.ext (by dsimp; try omega)
        simp only [this, Equiv.apply_symm_apply]
  refine ⟨bt, ⟨toFun, invFun, hleft, hright⟩, ⟨hcanon1, hcanon2, hle⟩, hcardS, ?_, ?_⟩
  · dsimp only [Equiv.coe_fn_mk, toFun]; rw [dif_pos rfl]
  · intro i j
    have hedges : ∀ a b : ℕ, (a, b) ∈ bt.edges 0 ↔
        (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 1 + bt1.size) ∨
        (a, b) ∈ bt1.edges 1 ∨ (a, b) ∈ bt2.edges (1 + bt1.size) := by
      intro a b
      simp [bt, BTree.edges, Prod.mk.injEq]
    have hb1 : ∀ p ∈ bt1.edges 1, 1 ≤ p.1 ∧ p.1 < 1 + bt1.size ∧ 1 ≤ p.2 ∧ p.2 < 1 + bt1.size := by
      intro p hp; have := bt1.edges_bounds 1 p hp; omega
    have hb2 : ∀ p ∈ bt2.edges (1 + bt1.size),
        1 + bt1.size ≤ p.1 ∧ 1 + bt1.size ≤ p.2 := by
      intro p hp; have := bt2.edges_bounds (1 + bt1.size) p hp; omega
    have hc1_S1 : c1 ∈ S1 := hroot1 ▸ (φ1 ⟨0, bt1.size_pos⟩).2
    have hc2_S2 : c2 ∈ S2 := hroot2 ▸ (φ2 ⟨0, bt2.size_pos⟩).2
    by_cases hi0 : i.val = 0
    · by_cases hj0 : j.val = 0
      · dsimp only [Equiv.coe_fn_mk, toFun]; rw [dif_pos hi0, dif_pos hj0]
        simp only [T.loopless.irrefl, false_iff]
        rintro (h | h) <;> rw [hedges] at h <;> rcases h with (⟨_, h⟩ | ⟨_, h⟩ | h | h)
        · omega
        · omega
        · have := hb1 _ h; omega
        · have := hb2 _ h; omega
        · omega
        · omega
        · have := hb1 _ h; omega
        · have := hb2 _ h; omega
      · by_cases hj1 : j.val < 1 + bt1.size
        · dsimp only [Equiv.coe_fn_mk, toFun]; rw [dif_pos hi0, dif_neg hj0, dif_pos hj1]
          rw [hN_eq _ (hS1sub _ (φ1 _).2)]
          have hne_c2 : (φ1 ⟨j.val - 1, by omega⟩).1 ≠ c2 := fun h =>
            Finset.disjoint_left.mp hdisj (h ▸ (φ1 _).2) hc2_S2
          simp only [hne_c2, or_false, hedges]
          constructor
          · intro heq
            have : (⟨j.val - 1, by omega⟩ : Fin bt1.size) = ⟨0, bt1.size_pos⟩ :=
              φ1.injective (Subtype.ext (heq.trans hroot1.symm))
            have hjv : j.val = 1 := by have := congrArg Fin.val this; dsimp at this; omega
            left; left; exact ⟨hi0, hjv⟩
          · rintro ((⟨_, hjv⟩ | ⟨_, hbad⟩ | h | h) | (⟨hbad, _⟩ | ⟨hbad, _⟩ | h | h))
            · have : (⟨j.val - 1, by omega⟩ : Fin bt1.size) = ⟨0, bt1.size_pos⟩ := Fin.ext (by dsimp; try omega)
              rw [this, hroot1]
            · omega
            · have := hb1 _ h; omega
            · have := hb2 _ h; omega
            · omega
            · omega
            · have := hb1 _ h; omega
            · have := hb2 _ h; omega
        · dsimp only [Equiv.coe_fn_mk, toFun]; rw [dif_pos hi0, dif_neg hj0, dif_neg hj1]
          rw [hN_eq _ (hS2sub _ (φ2 _).2)]
          have hne_c1 : (φ2 ⟨j.val - (1 + bt1.size), by have := j.isLt; omega⟩).1 ≠ c1 := fun h =>
            Finset.disjoint_left.mp hdisj hc1_S1 (h ▸ (φ2 _).2)
          simp only [hne_c1, false_or, hedges]
          constructor
          · intro heq
            have : (⟨j.val - (1 + bt1.size), by have := j.isLt; omega⟩ : Fin bt2.size) = ⟨0, bt2.size_pos⟩ :=
              φ2.injective (Subtype.ext (heq.trans hroot2.symm))
            have hjv : j.val = 1 + bt1.size := by have := congrArg Fin.val this; dsimp at this; omega
            left; right; left; exact ⟨hi0, hjv⟩
          · rintro ((⟨_, hbad⟩ | ⟨_, hjv⟩ | h | h) | (⟨hbad, _⟩ | ⟨hbad, _⟩ | h | h))
            · have := bt1.size_pos; omega
            · have : (⟨j.val - (1 + bt1.size), by have := j.isLt; omega⟩ : Fin bt2.size) = ⟨0, bt2.size_pos⟩ :=
                Fin.ext (by dsimp; try omega)
              rw [this, hroot2]
            · have := hb1 _ h; omega
            · have := hb2 _ h; omega
            · omega
            · omega
            · have := hb1 _ h; omega
            · have := hb2 _ h; omega
    · by_cases hi1 : i.val < 1 + bt1.size
      · by_cases hj0 : j.val = 0
        · dsimp only [Equiv.coe_fn_mk, toFun]; rw [dif_neg hi0, dif_pos hi1, dif_pos hj0]
          rw [T.adj_comm, hN_eq _ (hS1sub _ (φ1 _).2)]
          have hne_c2 : (φ1 ⟨i.val - 1, by omega⟩).1 ≠ c2 := fun h =>
            Finset.disjoint_left.mp hdisj (h ▸ (φ1 _).2) hc2_S2
          simp only [hne_c2, or_false, hedges]
          constructor
          · intro heq
            have : (⟨i.val - 1, by omega⟩ : Fin bt1.size) = ⟨0, bt1.size_pos⟩ :=
              φ1.injective (Subtype.ext (heq.trans hroot1.symm))
            have hiv : i.val = 1 := by have := congrArg Fin.val this; dsimp at this; omega
            right; left; exact ⟨hj0, hiv⟩
          · rintro ((⟨hbad, _⟩ | ⟨hbad, _⟩ | h | h) | (⟨_, hiv⟩ | ⟨_, hbad⟩ | h | h))
            · omega
            · omega
            · have := hb1 _ h; omega
            · have := hb2 _ h; omega
            · have : (⟨i.val - 1, by omega⟩ : Fin bt1.size) = ⟨0, bt1.size_pos⟩ := Fin.ext (by dsimp; try omega)
              rw [this, hroot1]
            · omega
            · have := hb1 _ h; omega
            · have := hb2 _ h; omega
        · by_cases hj1 : j.val < 1 + bt1.size
          · dsimp only [Equiv.coe_fn_mk, toFun]; rw [dif_neg hi0, dif_pos hi1, dif_neg hj0, dif_pos hj1]
            rw [hadj1]
            simp only [hedges]
            have hshift1 : (i.val, j.val) ∈ bt1.edges 1 ↔ (i.val - 1, j.val - 1) ∈ bt1.edges 0 := by
              have := @mem_edges_shift bt1 1 (i.val - 1) (j.val - 1)
              rwa [show i.val - 1 + 1 = i.val by omega, show j.val - 1 + 1 = j.val by omega] at this
            have hshift2 : (j.val, i.val) ∈ bt1.edges 1 ↔ (j.val - 1, i.val - 1) ∈ bt1.edges 0 := by
              have := @mem_edges_shift bt1 1 (j.val - 1) (i.val - 1)
              rwa [show j.val - 1 + 1 = j.val by omega, show i.val - 1 + 1 = i.val by omega] at this
            constructor
            · rintro (h | h)
              · left; right; right; left; exact hshift1.mpr h
              · right; right; right; left; exact hshift2.mpr h
            · rintro ((⟨h, _⟩ | ⟨h, _⟩ | h | h) | (⟨h, _⟩ | ⟨h, _⟩ | h | h))
              · omega
              · omega
              · left; exact hshift1.mp h
              · have := hb2 _ h; omega
              · omega
              · omega
              · right; exact hshift2.mp h
              · have := hb2 _ h; omega
          · dsimp only [Equiv.coe_fn_mk, toFun]; rw [dif_neg hi0, dif_pos hi1, dif_neg hj0, dif_neg hj1]
            have hna : ¬ T.Adj (φ1 ⟨i.val - 1, by omega⟩).1 (φ2 ⟨j.val - (1 + bt1.size), by have := j.isLt; omega⟩).1 :=
              hno_cross _ (φ1 _).2 _ (φ2 _).2
            simp only [hna, false_iff]
            rintro (h | h) <;> rw [hedges] at h <;> rcases h with (⟨h, _⟩ | ⟨h, _⟩ | h | h)
            · omega
            · omega
            · have := hb1 _ h; omega
            · have := hb2 _ h; omega
            · omega
            · omega
            · have := hb1 _ h; omega
            · have := hb2 _ h; omega
      · by_cases hj0 : j.val = 0
        · dsimp only [Equiv.coe_fn_mk, toFun]; rw [dif_neg hi0, dif_neg hi1, dif_pos hj0]
          rw [T.adj_comm, hN_eq _ (hS2sub _ (φ2 _).2)]
          have hne_c1 : (φ2 ⟨i.val - (1 + bt1.size), by have := i.isLt; omega⟩).1 ≠ c1 := fun h =>
            Finset.disjoint_left.mp hdisj hc1_S1 (h ▸ (φ2 _).2)
          simp only [hne_c1, false_or, hedges]
          constructor
          · intro heq
            have : (⟨i.val - (1 + bt1.size), by have := i.isLt; omega⟩ : Fin bt2.size) = ⟨0, bt2.size_pos⟩ :=
              φ2.injective (Subtype.ext (heq.trans hroot2.symm))
            have hiv : i.val = 1 + bt1.size := by have := congrArg Fin.val this; dsimp at this; omega
            right; right; left; exact ⟨hj0, hiv⟩
          · rintro ((⟨hbad, _⟩ | ⟨hbad, _⟩ | h | h) | (⟨_, hbad⟩ | ⟨_, hiv⟩ | h | h))
            · omega
            · omega
            · have := hb1 _ h; omega
            · have := hb2 _ h; omega
            · have := bt1.size_pos; omega
            · have : (⟨i.val - (1 + bt1.size), by have := i.isLt; omega⟩ : Fin bt2.size) = ⟨0, bt2.size_pos⟩ :=
                Fin.ext (by dsimp; try omega)
              rw [this, hroot2]
            · have := hb1 _ h; omega
            · have := hb2 _ h; omega
        · by_cases hj1 : j.val < 1 + bt1.size
          · dsimp only [Equiv.coe_fn_mk, toFun]; rw [dif_neg hi0, dif_neg hi1, dif_neg hj0, dif_pos hj1]
            have hna : ¬ T.Adj (φ2 ⟨i.val - (1 + bt1.size), by have := i.isLt; omega⟩).1 (φ1 ⟨j.val - 1, by omega⟩).1 :=
              fun h => hno_cross _ (φ1 _).2 _ (φ2 _).2 h.symm
            simp only [hna, false_iff]
            rintro (h | h) <;> rw [hedges] at h <;> rcases h with (⟨h, _⟩ | ⟨h, _⟩ | h | h)
            · omega
            · omega
            · have := hb1 _ h; omega
            · have := hb2 _ h; omega
            · omega
            · omega
            · have := hb1 _ h; omega
            · have := hb2 _ h; omega
          · dsimp only [Equiv.coe_fn_mk, toFun]; rw [dif_neg hi0, dif_neg hi1, dif_neg hj0, dif_neg hj1]
            rw [hadj2]
            simp only [hedges]
            have hshift1 : (i.val, j.val) ∈ bt2.edges (1 + bt1.size) ↔
                (i.val - (1 + bt1.size), j.val - (1 + bt1.size)) ∈ bt2.edges 0 := by
              have := @mem_edges_shift bt2 (1 + bt1.size) (i.val - (1 + bt1.size)) (j.val - (1 + bt1.size))
              rwa [show i.val - (1 + bt1.size) + (1 + bt1.size) = i.val by omega,
                   show j.val - (1 + bt1.size) + (1 + bt1.size) = j.val by omega] at this
            have hshift2 : (j.val, i.val) ∈ bt2.edges (1 + bt1.size) ↔
                (j.val - (1 + bt1.size), i.val - (1 + bt1.size)) ∈ bt2.edges 0 := by
              have := @mem_edges_shift bt2 (1 + bt1.size) (j.val - (1 + bt1.size)) (i.val - (1 + bt1.size))
              rwa [show j.val - (1 + bt1.size) + (1 + bt1.size) = j.val by omega,
                   show i.val - (1 + bt1.size) + (1 + bt1.size) = i.val by omega] at this
            constructor
            · rintro (h | h)
              · left; right; right; right; exact hshift1.mpr h
              · right; right; right; right; exact hshift2.mpr h
            · rintro ((⟨h, _⟩ | ⟨h, _⟩ | h | h) | (⟨h, _⟩ | ⟨h, _⟩ | h | h))
              · omega
              · omega
              · have := hb1 _ h; omega
              · left; exact hshift1.mp h
              · omega
              · omega
              · have := hb1 _ h; omega
              · right; exact hshift2.mp h

private lemma walk_lift_subset {V : Type*} (T : SimpleGraph V) {A B : Set V}
    {x y : A} (w : (T.induce A).Walk x y) (hall : ∀ z ∈ w.support, z.1 ∈ B) :
    (T.induce B).Reachable ⟨x.1, hall x w.start_mem_support⟩ ⟨y.1, hall y w.end_mem_support⟩ := by
  induction w with
  | nil => exact Reachable.refl _
  | @cons a b c hab q ih =>
    have ha : a.1 ∈ B := hall a (by simp)
    have hb : b.1 ∈ B := hall b (by simp)
    have hadj : (T.induce B).Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ := hab
    exact hadj.reachable.trans (ih fun z hz => hall z (by simp [hz]))

private lemma decomp_btree {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] :
    ∀ (m : ℕ) (S : Finset V) (u : V),
      S.card = m → u ∈ S →
      (T.induce (S : Set V)).IsTree →
      (T.neighborFinset u ∩ S).card ≤ 2 →
      (∀ v ∈ S, (T.neighborFinset v ∩ S).card ≤ 3) →
      ∃ (bt : BTree) (φ : Fin bt.size ≃ {v : V // v ∈ S}),
        bt.canon ∧ bt.size = S.card ∧
        (φ ⟨0, bt.size_pos⟩).1 = u ∧
        ∀ i j : Fin bt.size,
          T.Adj (φ i).1 (φ j).1 ↔ (i.val, j.val) ∈ bt.edges 0 ∨ (j.val, i.val) ∈ bt.edges 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S u hm hu htree hdu hdeg
    let N := T.neighborFinset u ∩ S
    have hN_card : N.card ≤ 2 := hdu
    have hN_mem : ∀ x, x ∈ N ↔ T.Adj u x ∧ x ∈ S := by
      intro x; simp [N, SimpleGraph.mem_neighborFinset]
    have hN_ne : ∀ x ∈ N, x ≠ u := fun x hx hxu => T.loopless.irrefl u (hxu ▸ (hN_mem x).mp hx).1
    let T' := T.induce ((S.erase u : Finset V) : Set V)
    have hreach_erase : ∀ v (hv : v ∈ S.erase u), ∃ (c : V) (hc : c ∈ N),
        T'.Reachable ⟨c, Finset.mem_erase.mpr ⟨hN_ne c hc, ((hN_mem c).mp hc).2⟩⟩ ⟨v, hv⟩ := by
      intro v hv
      have hvS : v ∈ S := Finset.mem_of_mem_erase hv
      have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
      obtain ⟨p, hp⟩ := htree.1.exists_isPath ⟨u, hu⟩ ⟨v, hvS⟩
      cases p with
      | nil => exact (hvu rfl).elim
      | @cons a b c hab q =>
        have hbS : b.1 ∈ S := b.2
        have hbu : b.1 ≠ u := fun h => T.loopless.irrefl u (h ▸ hab)
        have hbN : b.1 ∈ N := (hN_mem b.1).mpr ⟨hab, hbS⟩
        have hnotmem : ⟨u, hu⟩ ∉ q.support := by
          have hnd := hp.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        refine ⟨b.1, hbN, ?_⟩
        have hq : ∀ z ∈ q.support, z.1 ∈ (S.erase u : Set V) := by
          intro z hz
          exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun hzu => hnotmem (by
            have : z = ⟨u, hu⟩ := Subtype.ext hzu; rwa [← this]), z.2⟩)
        exact walk_lift_subset T q hq
    interval_cases hnc : N.card
    · have hS_eq : S = {u} := by
        ext v
        simp only [Finset.mem_singleton]
        constructor
        · intro hv
          by_contra hne
          obtain ⟨c, hcN, _⟩ := hreach_erase v (Finset.mem_erase.mpr ⟨hne, hv⟩)
          have hpos : 0 < N.card := Finset.card_pos.mpr ⟨c, hcN⟩
          omega
        · rintro rfl; exact hu
      have hcard1 : S.card = 1 := by rw [hS_eq, Finset.card_singleton]
      refine ⟨.leaf, ⟨fun _ => ⟨u, hu⟩, fun _ => ⟨0, by decide⟩,
        fun i => Fin.ext (by dsimp; have := i.isLt; simp [BTree.size] at this; omega),
        fun v => Subtype.ext (Finset.mem_singleton.mp (by rw [← hS_eq]; exact v.2)).symm⟩,
        trivial, by simp [BTree.size, hcard1], rfl, fun i j => ?_⟩
      simp [BTree.edges]
    · obtain ⟨c, hNc⟩ := Finset.card_eq_one.mp hnc
      have hcN : c ∈ N := by rw [hNc]; simp
      have hcu : c ≠ u := hN_ne c hcN
      have hac : T.Adj u c := ((hN_mem c).mp hcN).1
      have hcS : c ∈ S := ((hN_mem c).mp hcN).2
      let S1 := S.erase u
      have hcS1 : c ∈ S1 := Finset.mem_erase.mpr ⟨hcu, hcS⟩
      have hS1_lt : S1.card < m := by
        have := Finset.card_erase_add_one hu; dsimp [S1]; omega
      have htree1 : (T.induce (S1 : Set V)).IsTree := by
        have _ : Nonempty (S1 : Set V) := ⟨⟨c, hcS1⟩⟩
        refine ⟨SimpleGraph.Connected.mk (fun x y => ?_),
          induce_isAcyclic_subset T (fun z hz => Finset.mem_of_mem_erase hz) htree.2⟩
        obtain ⟨c1, hc1N, hr1⟩ := hreach_erase x.1 x.2
        obtain ⟨c2, hc2N, hr2⟩ := hreach_erase y.1 y.2
        have e1 : c1 = c := Finset.mem_singleton.mp (hNc ▸ hc1N)
        have e2 : c2 = c := Finset.mem_singleton.mp (hNc ▸ hc2N)
        subst e1; subst e2
        exact hr1.symm.trans hr2
      have hdc : (T.neighborFinset c ∩ S1).card ≤ 2 := by
        have hsub : T.neighborFinset c ∩ S1 = (T.neighborFinset c ∩ S).erase u := by
          ext z; simp [S1, Finset.mem_erase]; tauto
        have hu_mem : u ∈ T.neighborFinset c ∩ S :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset T c u).mpr hac.symm, hu⟩
        have hcard := Finset.card_erase_add_one hu_mem
        have hle := hdeg c hcS
        rw [hsub]; omega
      have hdeg1 : ∀ v ∈ S1, (T.neighborFinset v ∩ S1).card ≤ 3 := fun v hv =>
        (Finset.card_le_card (Finset.inter_subset_inter_left (Finset.erase_subset u S))).trans
          (hdeg v (Finset.mem_of_mem_erase hv))
      obtain ⟨bt1, φ1, hcan1, hsz1, hroot1, hadj1⟩ :=
        ih S1.card hS1_lt S1 c rfl hcS1 htree1 hdc hdeg1
      let bt := BTree.one bt1
      have hbt_sz : bt.size = 1 + bt1.size := rfl
      have hcardS : bt.size = S.card := by
        have := Finset.card_erase_add_one hu; dsimp [S1] at hsz1; omega
      let toFun : Fin bt.size → {v : V // v ∈ S} := fun i =>
        if h0 : i.val = 0 then ⟨u, hu⟩
        else ⟨(φ1 ⟨i.val - 1, by have := i.isLt; omega⟩).1,
          Finset.mem_of_mem_erase (φ1 _).2⟩
      let invFun : {v : V // v ∈ S} → Fin bt.size := fun v =>
        if hv : v.1 = u then ⟨0, bt.size_pos⟩
        else ⟨(φ1.symm ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩).val + 1, by
          have := (φ1.symm ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩).isLt; omega⟩
      have hleft : Function.LeftInverse invFun toFun := by
        intro i
        by_cases h0 : i.val = 0
        · dsimp only [toFun, invFun]; rw [dif_pos h0, dif_pos rfl]; exact Fin.ext h0.symm
        · dsimp only [toFun, invFun]; rw [dif_neg h0]
          have hne : (φ1 ⟨i.val - 1, by have := i.isLt; omega⟩).1 ≠ u :=
            (Finset.mem_erase.mp (φ1 _).2).1
          rw [dif_neg hne]
          simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
          exact Fin.ext (by dsimp; try omega)
      have hright : Function.RightInverse invFun toFun := by
        intro v
        by_cases hv : v.1 = u
        · dsimp only [toFun, invFun]; rw [dif_pos hv, dif_pos rfl]; exact Subtype.ext hv.symm
        · dsimp only [toFun, invFun]; rw [dif_neg hv]
          have hne0 : ¬ (φ1.symm ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩).val + 1 = 0 := by omega
          rw [dif_neg hne0]
          apply Subtype.ext
          have : (⟨(φ1.symm ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩).val + 1 - 1, by
              have := (φ1.symm ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩).isLt; omega⟩ : Fin bt1.size) =
              φ1.symm ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩ := Fin.ext (by dsimp; try omega)
          simp only [this, Equiv.apply_symm_apply]
      refine ⟨bt, ⟨toFun, invFun, hleft, hright⟩, hcan1, hcardS, by dsimp [toFun], fun i j => ?_⟩
      have hedges : ∀ a b : ℕ, (a, b) ∈ bt.edges 0 ↔ (a = 0 ∧ b = 1) ∨ (a, b) ∈ bt1.edges 1 := by
        intro a b; simp [bt, BTree.edges, Prod.mk.injEq]
      have hb1 : ∀ p ∈ bt1.edges 1, 1 ≤ p.1 ∧ 1 ≤ p.2 := fun p hp => by
        have := bt1.edges_bounds 1 p hp; omega
      by_cases hi0 : i.val = 0
      · by_cases hj0 : j.val = 0
        · dsimp only [Equiv.coe_fn_mk, toFun]; rw [dif_pos hi0, dif_pos hj0]
          simp only [T.loopless.irrefl, false_iff]
          rintro (h | h) <;> rw [hedges] at h <;> rcases h with (⟨_, h⟩ | h)
          · omega
          · have := hb1 _ h; omega
          · omega
          · have := hb1 _ h; omega
        · dsimp only [Equiv.coe_fn_mk, toFun]; rw [dif_pos hi0, dif_neg hj0]
          have hiff : T.Adj u (φ1 ⟨j.val - 1, by have := j.isLt; omega⟩).1 ↔
              (φ1 ⟨j.val - 1, by have := j.isLt; omega⟩).1 = c := by
            constructor
            · intro h
              have hm : (φ1 _).1 ∈ N := (hN_mem _).mpr ⟨h, Finset.mem_of_mem_erase (φ1 _).2⟩
              exact Finset.mem_singleton.mp (hNc ▸ hm)
            · intro h; rwa [h]
          rw [hiff]
          simp only [hedges]
          constructor
          · intro heq
            have : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin bt1.size) = ⟨0, bt1.size_pos⟩ :=
              φ1.injective (Subtype.ext (heq.trans hroot1.symm))
            have hj1 : j.val = 1 := by have := congrArg Fin.val this; dsimp at this; omega
            left; left; exact ⟨hi0, hj1⟩
          · rintro ((⟨_, hj1⟩ | h) | (⟨h, _⟩ | h))
            · have : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin bt1.size) = ⟨0, bt1.size_pos⟩ :=
                Fin.ext (by dsimp; try omega)
              rw [this, hroot1]
            · have := hb1 _ h; omega
            · omega
            · have := hb1 _ h; omega
      · by_cases hj0 : j.val = 0
        · dsimp only [Equiv.coe_fn_mk, toFun]; rw [dif_neg hi0, dif_pos hj0]
          have hiff : T.Adj (φ1 ⟨i.val - 1, by have := i.isLt; omega⟩).1 u ↔
              (φ1 ⟨i.val - 1, by have := i.isLt; omega⟩).1 = c := by
            rw [T.adj_comm]
            constructor
            · intro h
              have hm : (φ1 _).1 ∈ N := (hN_mem _).mpr ⟨h, Finset.mem_of_mem_erase (φ1 _).2⟩
              exact Finset.mem_singleton.mp (hNc ▸ hm)
            · intro h; rwa [h]
          rw [hiff]
          simp only [hedges]
          constructor
          · intro heq
            have : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin bt1.size) = ⟨0, bt1.size_pos⟩ :=
              φ1.injective (Subtype.ext (heq.trans hroot1.symm))
            have hi1 : i.val = 1 := by have := congrArg Fin.val this; dsimp at this; omega
            right; left; exact ⟨hj0, hi1⟩
          · rintro ((⟨h, _⟩ | h) | (⟨_, hi1⟩ | h))
            · omega
            · have := hb1 _ h; omega
            · have : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin bt1.size) = ⟨0, bt1.size_pos⟩ :=
                Fin.ext (by dsimp; try omega)
              rw [this, hroot1]
            · have := hb1 _ h; omega
        · dsimp only [Equiv.coe_fn_mk, toFun]; rw [dif_neg hi0, dif_neg hj0]
          rw [hadj1]
          simp only [hedges]
          have hshift1 : (i.val, j.val) ∈ bt1.edges 1 ↔ (i.val - 1, j.val - 1) ∈ bt1.edges 0 := by
            have := @mem_edges_shift bt1 1 (i.val - 1) (j.val - 1)
            rwa [show i.val - 1 + 1 = i.val by omega, show j.val - 1 + 1 = j.val by omega] at this
          have hshift2 : (j.val, i.val) ∈ bt1.edges 1 ↔ (j.val - 1, i.val - 1) ∈ bt1.edges 0 := by
            have := @mem_edges_shift bt1 1 (j.val - 1) (i.val - 1)
            rwa [show j.val - 1 + 1 = j.val by omega, show i.val - 1 + 1 = i.val by omega] at this
          constructor
          · rintro (h | h)
            · left; right; exact hshift1.mpr h
            · right; right; exact hshift2.mpr h
          · rintro ((⟨h, _⟩ | h) | (⟨h, _⟩ | h))
            · omega
            · left; exact hshift1.mp h
            · omega
            · right; exact hshift2.mp h
    · -- N.card = 2: two children c1, c2
      obtain ⟨c1, c2, hc12, hNeq⟩ := Finset.card_eq_two.mp hnc
      have hc1N : c1 ∈ N := by rw [hNeq]; simp
      have hc2N : c2 ∈ N := by rw [hNeq]; simp
      have hc1u : c1 ≠ u := hN_ne c1 hc1N
      have hc2u : c2 ≠ u := hN_ne c2 hc2N
      have hac1 : T.Adj u c1 := ((hN_mem c1).mp hc1N).1
      have hac2 : T.Adj u c2 := ((hN_mem c2).mp hc2N).1
      have hc1S : c1 ∈ S := ((hN_mem c1).mp hc1N).2
      have hc2S : c2 ∈ S := ((hN_mem c2).mp hc2N).2
      have hc1' : c1 ∈ S.erase u := Finset.mem_erase.mpr ⟨hc1u, hc1S⟩
      have hc2' : c2 ∈ S.erase u := Finset.mem_erase.mpr ⟨hc2u, hc2S⟩
      classical
      let S1 := (S.erase u).filter (fun v => ∃ hv : v ∈ S.erase u, T'.Reachable ⟨c1, hc1'⟩ ⟨v, hv⟩)
      let S2 := (S.erase u) \ S1
      have hpart : S1 ∪ S2 = S.erase u := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
      have hdisj : Disjoint S1 S2 := Finset.disjoint_sdiff
      have hc1S1 : c1 ∈ S1 := Finset.mem_filter.mpr ⟨hc1', hc1', Reachable.refl _⟩
      have hnot_reach12 : ¬ T'.Reachable ⟨c1, hc1'⟩ ⟨c2, hc2'⟩ := by
        intro hr
        obtain ⟨q, hq⟩ := hr.exists_isPath
        have hsub : ((S.erase u : Finset V) : Set V) ⊆ (S : Set V) :=
          fun z hz => Finset.mem_of_mem_erase hz
        let qS : (T.induce (S : Set V)).Walk ⟨c1, hc1S⟩ ⟨c2, hc2S⟩ :=
          q.map (SimpleGraph.induceHomOfLE T hsub).toHom
        have hqS_path : qS.IsPath := hq.map (SimpleGraph.induceHomOfLE T hsub).injective
        have hu_not_qS : ⟨u, hu⟩ ∉ qS.support := by
          intro hmem
          have hmem' : ⟨u, hu⟩ ∈ (q.map (SimpleGraph.induceHomOfLE T hsub).toHom).support := hmem
          rw [Walk.support_map, List.mem_map] at hmem'
          rcases hmem' with ⟨z, _, hz⟩
          exact (Finset.mem_erase.mp z.2).1 (congrArg Subtype.val hz)
        let p1 : (T.induce (S : Set V)).Walk ⟨u, hu⟩ ⟨c2, hc2S⟩ :=
          Walk.cons (show (T.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨c2, hc2S⟩ from hac2) Walk.nil
        let p2 : (T.induce (S : Set V)).Walk ⟨u, hu⟩ ⟨c2, hc2S⟩ :=
          Walk.cons (show (T.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨c1, hc1S⟩ from hac1) qS
        have hp1 : p1.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by
          simp only [Walk.support_nil, List.mem_singleton]; intro h
          exact hc2u (congrArg Subtype.val h).symm)
        have hp2 : p2.IsPath := Walk.IsPath.cons hqS_path hu_not_qS
        have heq := (htree.existsUnique_path ⟨u, hu⟩ ⟨c2, hc2S⟩).unique hp1 hp2
        have hlen := congrArg Walk.length heq
        have hq_pos : 0 < q.length := by
          cases q with
          | nil => exact (hc12 rfl).elim
          | cons _ _ => simp
        have hp1_len : p1.length = 1 := rfl
        have hp2_len : p2.length = q.length + 1 :=
          congrArg (· + 1) (Walk.length_map (T.induceHomOfLE hsub).toHom q)
        omega
      have hc2S2 : c2 ∈ S2 := by
        refine Finset.mem_sdiff.mpr ⟨hc2', fun h => ?_⟩
        obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp h
        exact hnot_reach12 hr
      have hno_cross : ∀ x ∈ S1, ∀ y ∈ S2, ¬ T.Adj x y := by
        intro x hx y hy hadj
        obtain ⟨hx', _, hrx⟩ := Finset.mem_filter.mp hx
        have hy' : y ∈ S.erase u := (Finset.mem_sdiff.mp hy).1
        have hry : T'.Reachable ⟨c1, hc1'⟩ ⟨y, hy'⟩ :=
          hrx.trans (show T'.Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hadj).reachable
        exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hy', hy', hry⟩)
      have htree1 : (T.induce (S1 : Set V)).IsTree := by
        have _ : Nonempty (S1 : Set V) := ⟨⟨c1, hc1S1⟩⟩
        refine ⟨SimpleGraph.Connected.mk (fun x y => ?_),
          induce_isAcyclic_subset T (fun z hz => Finset.mem_of_mem_erase (Finset.mem_filter.mp hz).1) htree.2⟩
        have hto : ∀ a : {v // v ∈ S1}, (T.induce (S1 : Set V)).Reachable ⟨c1, hc1S1⟩ a := by
          intro a
          obtain ⟨ha', _, hr⟩ := Finset.mem_filter.mp a.2
          obtain ⟨w⟩ := hr
          have hall : ∀ z ∈ w.support, z.1 ∈ (S1 : Set V) := by
            intro z hz
            have hrz : T'.Reachable ⟨c1, hc1'⟩ z := ⟨w.takeUntil z hz⟩
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨z.2, z.2, hrz⟩)
          exact walk_lift_subset T w hall
        exact (hto x).symm.trans (hto y)
      have htree2 : (T.induce (S2 : Set V)).IsTree := by
        have _ : Nonempty (S2 : Set V) := ⟨⟨c2, hc2S2⟩⟩
        refine ⟨SimpleGraph.Connected.mk (fun x y => ?_),
          induce_isAcyclic_subset T (fun z hz => Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hz).1) htree.2⟩
        have hto : ∀ a : {v // v ∈ S2}, (T.induce (S2 : Set V)).Reachable ⟨c2, hc2S2⟩ a := by
          intro a
          have ha' : a.1 ∈ S.erase u := (Finset.mem_sdiff.mp a.2).1
          obtain ⟨c0, hc0N, hr0⟩ := hreach_erase a.1 ha'
          have hc0_eq : c0 = c2 := by
            have hm : c0 = c1 ∨ c0 = c2 := by simpa [hNeq] using hc0N
            rcases hm with rfl | rfl
            · exact ((Finset.mem_sdiff.mp a.2).2 (Finset.mem_filter.mpr ⟨ha', ha', hr0⟩)).elim
            · rfl
          have hr2 : T'.Reachable ⟨c2, hc2'⟩ ⟨a.1, ha'⟩ := by
            have hpt : (⟨c0, Finset.mem_erase.mpr ⟨hN_ne c0 hc0N, ((hN_mem c0).mp hc0N).2⟩⟩ : {v // v ∈ S.erase u}) = ⟨c2, hc2'⟩ := Subtype.ext hc0_eq
            exact hpt ▸ hr0
          obtain ⟨w⟩ := hr2
          have hall : ∀ z ∈ w.support, z.1 ∈ (S2 : Set V) := by
            intro z hz
            refine Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨z.2, fun hz1 => ?_⟩)
            obtain ⟨_, _, hr1z⟩ := Finset.mem_filter.mp hz1
            have hr2z : T'.Reachable ⟨c2, hc2'⟩ z := ⟨w.takeUntil z hz⟩
            exact hnot_reach12 (hr1z.trans hr2z.symm)
          exact walk_lift_subset T w hall
        exact (hto x).symm.trans (hto y)
      have hS1_lt : S1.card < m := by
        have h1 : S1.card ≤ (S.erase u).card := Finset.card_le_card (Finset.filter_subset _ _)
        have h2 := Finset.card_erase_add_one hu; omega
      have hS2_lt : S2.card < m := by
        have h1 : S2.card ≤ (S.erase u).card := Finset.card_le_card Finset.sdiff_subset
        have h2 := Finset.card_erase_add_one hu; omega
      have hdeg_drop : ∀ {A : Finset V} {c : V}, A ⊆ S.erase u → c ∈ A → T.Adj u c →
          (T.neighborFinset c ∩ A).card ≤ 2 := by
        intro A c hA hcA hac
        have hsub : T.neighborFinset c ∩ A ⊆ (T.neighborFinset c ∩ S).erase u := by
          intro z hz
          have h1 := Finset.mem_inter.mp hz
          have h2 := Finset.mem_erase.mp (hA h1.2)
          exact Finset.mem_erase.mpr ⟨h2.1, Finset.mem_inter.mpr ⟨h1.1, h2.2⟩⟩
        have hu_mem : u ∈ T.neighborFinset c ∩ S :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset T c u).mpr hac.symm, hu⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one hu_mem
        have h3 := hdeg c (Finset.mem_of_mem_erase (hA hcA))
        omega
      have hdc1 := hdeg_drop (Finset.filter_subset _ _) hc1S1 hac1
      have hdc2 := hdeg_drop Finset.sdiff_subset hc2S2 hac2
      have hdeg1 : ∀ v ∈ S1, (T.neighborFinset v ∩ S1).card ≤ 3 := fun v hv =>
        (Finset.card_le_card (Finset.inter_subset_inter_left (fun z hz =>
          Finset.mem_of_mem_erase (Finset.mem_filter.mp hz).1))).trans
            (hdeg v (Finset.mem_of_mem_erase (Finset.mem_filter.mp hv).1))
      have hdeg2 : ∀ v ∈ S2, (T.neighborFinset v ∩ S2).card ≤ 3 := fun v hv =>
        (Finset.card_le_card (Finset.inter_subset_inter_left (fun z hz =>
          Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hz).1))).trans
            (hdeg v (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hv).1))
      obtain ⟨bt1, φ1, hcan1, hsz1, hroot1, hadj1⟩ :=
        ih S1.card hS1_lt S1 c1 rfl hc1S1 htree1 hdc1 hdeg1
      obtain ⟨bt2, φ2, hcan2, hsz2, hroot2, hadj2⟩ :=
        ih S2.card hS2_lt S2 c2 rfl hc2S2 htree2 hdc2 hdeg2
      have hN_iff : ∀ x ∈ S, T.Adj u x ↔ x = c1 ∨ x = c2 := by
        intro x hx
        have : x ∈ N ↔ x = c1 ∨ x = c2 := by simp [hNeq]
        rw [← this, hN_mem]
        exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
      rcases BTree.le_total bt1 bt2 with hle | hle
      · exact combine_two T hu hpart hdisj hno_cross hN_iff hcan1 hcan2 hle
          φ1 φ2 hsz1 hsz2 hroot1 hroot2 hadj1 hadj2
      · exact combine_two T hu (by rw [Finset.union_comm]; exact hpart) hdisj.symm
          (fun x hx y hy h => hno_cross y hy x hx h.symm)
          (fun x hx => (hN_iff x hx).trans or_comm)
          hcan2 hcan1 hle φ2 φ1 hsz2 hsz1 hroot2 hroot1 hadj2 hadj1

end KotzigSmallSubcubic


private theorem kotzig_subcubic_pos {V : Type} [Finite V]
    (T : SimpleGraph V) (hcard : Nat.card V ≤ 10) (htree : T.IsTree)
    (n : ℕ) (hncard : T.edgeSet.ncard = n) (hn_pos : 1 ≤ n)
    (hdegle3 : ∀ v : V, (T.neighborSet v).ncard ≤ 3) :
    ∃ e : V ↪ Fin (2 * n + 1), Function.Injective (fun d : T.Dart => e d.snd - e d.fst) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hdeg_le : ∀ v : V, T.degree v ≤ 3 := by
    intro v
    have h := hdegle3 v
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset,
      SimpleGraph.card_neighborFinset_eq_degree] at h
    exact h
  have hcardV : Fintype.card V ≤ 10 := by simpa [Nat.card_eq_fintype_card] using hcard
  have hedge_card : T.edgeFinset.card = n := by
    rw [← hncard, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  have hcard_eq : Fintype.card V = n + 1 := by
    have ht := htree.card_edgeFinset
    omega
  have hn_le : n ≤ 9 := by omega

  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨r, hr_deg⟩ := htree.exists_vert_degree_one_of_nontrivial
  have hr_card : (T.neighborFinset r).card = 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hr_deg
  obtain ⟨u, hru_set⟩ := Finset.card_eq_one.mp hr_card
  have hru_adj : T.Adj r u :=
    (SimpleGraph.mem_neighborFinset T r u).mp (by rw [hru_set]; simp)
  have hru_ne : u ≠ r := (T.ne_of_adj hru_adj).symm
  let S : Finset V := Finset.univ.erase r
  have huS : u ∈ S := Finset.mem_erase.mpr ⟨hru_ne, Finset.mem_univ u⟩
  have hScard : S.card = n := by
    have h1 := Finset.card_erase_add_one (Finset.mem_univ r)
    rw [Finset.card_univ] at h1
    change S.card + 1 = Fintype.card V at h1
    omega
  have htreeS : (T.induce (S : Set V)).IsTree := by
    have _ : Nonempty (S : Set V) := ⟨⟨u, huS⟩⟩
    refine ⟨SimpleGraph.Connected.mk (fun x y => ?_), ?_⟩
    · have hto : ∀ (v : V) (hv : v ∈ S), (T.induce (S : Set V)).Reachable ⟨u, huS⟩ ⟨v, hv⟩ := by
        intro v hv
        obtain ⟨p, hp⟩ := htree.1.exists_isPath r v
        cases p with
        | nil => exact ((Finset.mem_erase.mp hv).1 rfl).elim
        | @cons a0 b c hab q =>
          have hb : b = u := Finset.mem_singleton.mp (hru_set ▸ (SimpleGraph.mem_neighborFinset T r b).mpr hab)
          subst hb
          have hr_not : r ∉ q.support := by
            have hnd := hp.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1
          have hqS : ∀ z ∈ q.support, z ∈ (S : Set V) := fun z hz =>
            Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun hzr => hr_not (hzr ▸ hz), Finset.mem_univ z⟩)
          have hl : ∀ {x y : V} (w : T.Walk x y) (hw : ∀ z ∈ w.support, z ∈ (S : Set V)),
              (T.induce (S : Set V)).Reachable ⟨x, hw x w.start_mem_support⟩ ⟨y, hw y w.end_mem_support⟩ := by
            intro x y w
            induction w with
            | nil => intro _; exact SimpleGraph.Reachable.refl _
            | @cons x1 x2 x3 h12 w' ihw =>
              intro hw
              have h1 := hw x1 (by simp)
              have h2 := hw x2 (by simp)
              exact (show (T.induce (S : Set V)).Adj ⟨x1, h1⟩ ⟨x2, h2⟩ from h12).reachable.trans
                (ihw fun z hz => hw z (by simp [hz]))
          exact hl q hqS
      exact (hto x.1 x.2).symm.trans (hto y.1 y.2)
    · intro v c hc
      exact htree.2 (c.map (SimpleGraph.Embedding.induce (G := T) (S : Set V)).toHom)
        (hc.map (SimpleGraph.Embedding.induce (G := T) (S : Set V)).injective)
  have hdu : (T.neighborFinset u ∩ S).card ≤ 2 := by
    have hsub : T.neighborFinset u ∩ S = (T.neighborFinset u).erase r := by
      ext z; simp [S, Finset.mem_erase, and_comm]
    have hr_mem : r ∈ T.neighborFinset u := (SimpleGraph.mem_neighborFinset T u r).mpr hru_adj.symm
    have h1 := Finset.card_erase_add_one hr_mem
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
    have h2 := hdeg_le u
    rw [hsub]; omega
  have hdegS : ∀ v ∈ S, (T.neighborFinset v ∩ S).card ≤ 3 := fun v _ =>
    (Finset.card_le_card Finset.inter_subset_left).trans
      (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg_le v)
  obtain ⟨bt, φ, hcan, hbtsz, hroot, hadj⟩ :=
    KotzigSmallSubcubic.decomp_btree T n S u hScard huS htreeS hdu hdegS
  have hbt_n : bt.size = n := by omega
  have hchk := KotzigSmallSubcubic.checkGraceful_of_canon hcan (by omega) (by omega)
  obtain ⟨e0, he0⟩ := KotzigSmallSubcubic.labeling_of_checkGraceful bt hchk
  let ψ_to : Fin (bt.size + 1) → V := fun i =>
    if h0 : i.val = 0 then r else (φ ⟨i.val - 1, by have := i.isLt; omega⟩).1
  let ψ_inv : V → Fin (bt.size + 1) := fun v =>
    if hv : v = r then ⟨0, by omega⟩
    else ⟨(φ.symm ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩⟩).val + 1, by
      have := (φ.symm ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩⟩).isLt; omega⟩
  have hψ_left : Function.LeftInverse ψ_inv ψ_to := by
    intro i
    by_cases h0 : i.val = 0
    · dsimp only [ψ_to, ψ_inv]; rw [dif_pos h0, dif_pos rfl]; exact Fin.ext h0.symm
    · dsimp only [ψ_to, ψ_inv]; rw [dif_neg h0]
      have hne : (φ ⟨i.val - 1, by have := i.isLt; omega⟩).1 ≠ r := (Finset.mem_erase.mp (φ _).2).1
      rw [dif_neg hne]
      simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
      exact Fin.ext (by dsimp; try omega)
  have hψ_right : Function.RightInverse ψ_inv ψ_to := by
    intro v
    by_cases hv : v = r
    · dsimp only [ψ_to, ψ_inv]; rw [dif_pos hv, dif_pos rfl]; exact hv.symm
    · dsimp only [ψ_to, ψ_inv]; rw [dif_neg hv]
      have hne0 : ¬ (φ.symm ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩⟩).val + 1 = 0 := by omega
      rw [dif_neg hne0]
      have : (⟨(φ.symm ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩⟩).val + 1 - 1, by
          have := (φ.symm ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩⟩).isLt; omega⟩ : Fin bt.size) =
          φ.symm ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩⟩ := Fin.ext (by dsimp; try omega)
      simp only [this, Equiv.apply_symm_apply]
  let ψ : Fin (bt.size + 1) ≃ V := ⟨ψ_to, ψ_inv, hψ_left, hψ_right⟩
  have hψ_adj : ∀ i j : Fin (bt.size + 1), T.Adj (ψ i) (ψ j) →
      (i.val, j.val) ∈ (0, 1) :: bt.edges 1 ∨ (j.val, i.val) ∈ (0, 1) :: bt.edges 1 := by
    intro i j hij
    by_cases hi0 : i.val = 0
    · by_cases hj0 : j.val = 0
      · dsimp only [ψ, Equiv.coe_fn_mk, ψ_to] at hij
        rw [dif_pos hi0, dif_pos hj0] at hij
        exact (T.loopless.irrefl r hij).elim
      · dsimp only [ψ, Equiv.coe_fn_mk, ψ_to] at hij
        rw [dif_pos hi0, dif_neg hj0] at hij
        have heq : (φ ⟨j.val - 1, by have := j.isLt; omega⟩).1 = u :=
          Finset.mem_singleton.mp (hru_set ▸ (SimpleGraph.mem_neighborFinset T r _).mpr hij)
        have hj1 : j.val = 1 := by
          have := congrArg Fin.val (φ.injective (Subtype.ext (heq.trans hroot.symm)))
          dsimp at this; omega
        left
        rw [List.mem_cons]
        left
        exact Prod.ext hi0 hj1
    · by_cases hj0 : j.val = 0
      · dsimp only [ψ, Equiv.coe_fn_mk, ψ_to] at hij
        rw [dif_neg hi0, dif_pos hj0] at hij
        have heq : (φ ⟨i.val - 1, by have := i.isLt; omega⟩).1 = u :=
          Finset.mem_singleton.mp (hru_set ▸ (SimpleGraph.mem_neighborFinset T r _).mpr hij.symm)
        have hi1 : i.val = 1 := by
          have := congrArg Fin.val (φ.injective (Subtype.ext (heq.trans hroot.symm)))
          dsimp at this; omega
        right
        rw [List.mem_cons]
        left
        exact Prod.ext hj0 hi1
      · dsimp only [ψ, Equiv.coe_fn_mk, ψ_to] at hij
        rw [dif_neg hi0, dif_neg hj0] at hij
        have h := (hadj ⟨i.val - 1, by have := i.isLt; omega⟩ ⟨j.val - 1, by have := j.isLt; omega⟩).mp hij
        rcases h with h | h
        · left; right
          have hs := (@KotzigSmallSubcubic.mem_edges_shift bt 1 (i.val - 1) (j.val - 1)).mpr h
          rwa [show i.val - 1 + 1 = i.val by omega, show j.val - 1 + 1 = j.val by omega] at hs
        · right; right
          have hs := (@KotzigSmallSubcubic.mem_edges_shift bt 1 (j.val - 1) (i.val - 1)).mpr h
          rwa [show j.val - 1 + 1 = j.val by omega, show i.val - 1 + 1 = i.val by omega] at hs
  let castFin : Fin (2 * bt.size + 1) ≃ Fin (2 * n + 1) := Equiv.cast (by rw [hbt_n])
  let e : V ↪ Fin (2 * n + 1) :=
    (ψ.symm.toEmbedding.trans e0).trans castFin.toEmbedding
  refine ⟨e, fun d₁ d₂ hdiff => ?_⟩
  have h1 := hψ_adj (ψ.symm d₁.fst) (ψ.symm d₁.snd) (by simp [d₁.adj])
  have h2 := hψ_adj (ψ.symm d₂.fst) (ψ.symm d₂.snd) (by simp [d₂.adj])
  have hsub_eq : e0 (ψ.symm d₁.snd) - e0 (ψ.symm d₁.fst) =
      e0 (ψ.symm d₂.snd) - e0 (ψ.symm d₂.fst) := by
    have hcast_sub : ∀ a b : Fin (2 * bt.size + 1), castFin (a - b) = castFin a - castFin b := by
      intro a b
      cases hbt_n
      rfl
    apply castFin.injective
    rw [hcast_sub, hcast_sub]
    exact hdiff
  obtain ⟨hfst, hsnd⟩ := he0 _ _ _ _ h1 h2 hsub_eq
  ext
  · exact ψ.symm.injective hfst
  · exact ψ.symm.injective hsnd

namespace KotzigSmallDeg4

open SimpleGraph Finset
open scoped Classical

inductive RTree : Type
  | node : List RTree → RTree

mutual
  def RTree.size : RTree → ℕ
    | .node cs => 1 + RTree.listSize cs

  def RTree.listSize : List RTree → ℕ
    | [] => 0
    | t :: ts => t.size + RTree.listSize ts
end

lemma RTree.size_pos (t : RTree) : 1 ≤ t.size := by
  cases t with
  | node cs => simp [RTree.size]

lemma RTree.length_le_listSize : ∀ cs : List RTree, cs.length ≤ RTree.listSize cs
  | [] => by simp [RTree.listSize]
  | t :: ts => by
    have ht := RTree.size_pos t
    have hts := RTree.length_le_listSize ts
    simp only [List.length_cons, RTree.listSize]
    omega

lemma RTree.mem_size_bound : ∀ {cs : List RTree} {c : RTree},
    c ∈ cs → c.size + cs.length ≤ RTree.listSize cs + 1
  | [], _, h => by simp at h
  | t :: ts, c, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | hc
    · have hts := RTree.length_le_listSize ts
      simp only [List.length_cons, RTree.listSize]
      omega
    · have ht := RTree.size_pos t
      have ih := RTree.mem_size_bound hc
      simp only [List.length_cons, RTree.listSize]
      omega

mutual
  def RTree.code : RTree → List ℕ
    | .node cs => (1 + RTree.listSize cs) :: RTree.listCode cs ++ [0]

  def RTree.listCode : List RTree → List ℕ
    | [] => []
    | t :: ts => t.code ++ RTree.listCode ts
end

def lexLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a == b then lexLe as bs else false

lemma lexLe_trans : ∀ {l₁ l₂ l₃ : List ℕ},
    lexLe l₁ l₂ = true → lexLe l₂ l₃ = true → lexLe l₁ l₃ = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h12, _ => by simp [lexLe] at h12
  | _ :: _, _ :: _, [], _, h23 => by simp [lexLe] at h23
  | a :: as, b :: bs, c :: cs, h12, h23 => by
    simp only [lexLe] at h12 h23 ⊢
    by_cases hab : a < b
    · by_cases hbc : b < c
      · rw [if_pos (by omega)]
      · simp only [hbc, ↓reduceIte] at h23
        by_cases hbeq : b == c
        · simp only [beq_iff_eq] at hbeq
          rw [if_pos (by omega)]
        · simp only [hbeq, ↓reduceIte, Bool.false_eq_true] at h23
    · simp only [hab, ↓reduceIte] at h12
      by_cases haeq : a == b
      · simp only [haeq, ↓reduceIte] at h12
        simp only [beq_iff_eq] at haeq
        subst haeq
        by_cases hbc : a < c
        · rw [if_pos hbc]
        · simp only [hbc, ↓reduceIte] at h23 ⊢
          by_cases hac : a == c
          · simp only [hac, ↓reduceIte] at h23 ⊢
            exact lexLe_trans h12 h23
          · simp only [hac, ↓reduceIte, Bool.false_eq_true] at h23
      · simp only [haeq, ↓reduceIte, Bool.false_eq_true] at h12

lemma lexLe_total : ∀ (l₁ l₂ : List ℕ), lexLe l₁ l₂ = true ∨ lexLe l₂ l₁ = true
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | a :: as, b :: bs => by
    simp only [lexLe]
    by_cases hab : a < b
    · left; rw [if_pos hab]
    · by_cases hba : b < a
      · right; rw [if_pos hba]
      · have heq : a = b := by omega
        subst heq
        simp only [lt_self_iff_false, ↓reduceIte, beq_self_eq_true]
        exact lexLe_total as bs

def RTree.le (t₁ t₂ : RTree) : Bool := lexLe t₁.code t₂.code

lemma RTree.le_trans {a b c : RTree} (h1 : RTree.le a b = true) (h2 : RTree.le b c = true) :
    RTree.le a c = true := lexLe_trans h1 h2

lemma RTree.le_total (a b : RTree) : RTree.le a b = true ∨ RTree.le b a = true :=
  lexLe_total a.code b.code

mutual
  def RTree.Canon : RTree → Prop
    | .node cs => cs.Pairwise (fun a b => RTree.le a b = true) ∧ RTree.ListCanon cs

  def RTree.ListCanon : List RTree → Prop
    | [] => True
    | t :: ts => t.Canon ∧ RTree.ListCanon ts
end

lemma RTree.canon_of_mem_listCanon : ∀ {cs : List RTree} {c : RTree},
    RTree.ListCanon cs → c ∈ cs → c.Canon
  | [], _, _, h => by simp at h
  | t :: ts, c, h, hm => by
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact h.1
    · exact RTree.canon_of_mem_listCanon h.2 hm

lemma RTree.listCanon_of_forall : ∀ {cs : List RTree},
    (∀ c ∈ cs, c.Canon) → RTree.ListCanon cs
  | [], _ => trivial
  | t :: ts, h => ⟨h t (by simp), RTree.listCanon_of_forall (fun c hc => h c (by simp [hc]))⟩

mutual
  def RTree.edges (off : ℕ) : RTree → List (ℕ × ℕ)
    | .node cs => RTree.edgesList off (off + 1) cs

  def RTree.edgesList (root off : ℕ) : List RTree → List (ℕ × ℕ)
    | [] => []
    | t :: ts => (root, off) :: RTree.edges off t ++ RTree.edgesList root (off + t.size) ts
end

mutual
  lemma RTree.edges_shift : ∀ (t : RTree) (off d i j : ℕ),
      (i, j) ∈ RTree.edges off t → (d + i, d + j) ∈ RTree.edges (d + off) t
    | .node cs, off, d, i, j, h => by
      simp only [RTree.edges] at h ⊢
      have := RTree.edgesList_shift cs off (off + 1) d i j h
      rwa [show d + (off + 1) = d + off + 1 by omega] at this

  lemma RTree.edgesList_shift : ∀ (ts : List RTree) (r off d i j : ℕ),
      (i, j) ∈ RTree.edgesList r off ts → (d + i, d + j) ∈ RTree.edgesList (d + r) (d + off) ts
    | [], _, _, _, _, _, h => by simp [RTree.edgesList] at h
    | t :: ts, r, off, d, i, j, h => by
      simp only [RTree.edgesList, List.mem_cons, List.mem_append] at h ⊢
      rcases h with (h0 | h1) | h2
      · left; left
        rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
        rfl
      · left; right
        exact RTree.edges_shift t off d i j h1
      · right
        have := RTree.edgesList_shift ts r (off + t.size) d i j h2
        rwa [show d + (off + t.size) = d + off + t.size by omega] at this
end

def table5 : RTree → List ℕ
  | .node [.node [], .node [], .node [], .node []] => [0, 1, 2, 3, 4]
  | _ => []

def table6 : RTree → List ℕ
  | .node [.node [], .node [], .node [], .node [], .node []] => [0, 1, 2, 3, 4, 5]
  | .node [.node [], .node [], .node [], .node [.node []]] => [0, 3, 4, 5, 2, 1]
  | _ => []

def table7 : RTree → List ℕ
  | .node [.node [], .node [], .node [], .node [], .node [], .node []] => [0, 1, 2, 3, 4, 5, 6]
  | .node [.node [], .node [], .node [], .node [], .node [.node []]] => [0, 3, 4, 5, 6, 2, 1]
  | .node [.node [], .node [], .node [], .node [.node [], .node []]] => [0, 4, 5, 6, 3, 1, 2]
  | .node [.node [], .node [], .node [], .node [.node [.node []]]] => [0, 4, 5, 6, 3, 1, 2]
  | .node [.node [], .node [], .node [.node []], .node [.node []]] => [0, 4, 6, 1, 3, 5, 2]
  | _ => []

def table8 : RTree → List ℕ
  | .node [.node [], .node [], .node [], .node [], .node [], .node [], .node []] => [0, 1, 2, 3, 4, 5, 6, 7]
  | .node [.node [], .node [], .node [], .node [], .node [], .node [.node []]] => [0, 3, 4, 5, 6, 7, 2, 1]
  | .node [.node [], .node [], .node [], .node [], .node [.node [], .node []]] => [0, 4, 5, 6, 7, 3, 1, 2]
  | .node [.node [], .node [], .node [], .node [], .node [.node [.node []]]] => [0, 4, 5, 6, 7, 3, 1, 2]
  | .node [.node [], .node [], .node [], .node [.node []], .node [.node []]] => [0, 4, 6, 7, 1, 3, 5, 2]
  | .node [.node [], .node [], .node [], .node [.node [], .node [], .node []]] => [0, 5, 6, 7, 4, 1, 2, 3]
  | .node [.node [], .node [], .node [], .node [.node [], .node [.node []]]] => [0, 5, 6, 7, 4, 1, 2, 3]
  | .node [.node [], .node [], .node [], .node [.node [.node [], .node []]]] => [0, 5, 6, 7, 4, 1, 2, 3]
  | .node [.node [], .node [], .node [], .node [.node [.node [.node []]]]] => [0, 5, 6, 7, 4, 1, 3, 2]
  | .node [.node [], .node [], .node [.node []], .node [.node [], .node []]] => [0, 5, 7, 6, 2, 1, 3, 4]
  | .node [.node [], .node [], .node [.node []], .node [.node [.node []]]] => [0, 3, 6, 1, 5, 7, 2, 4]
  | .node [.node [], .node [.node []], .node [.node []], .node [.node []]] => [0, 7, 1, 4, 5, 3, 6, 2]
  | _ => []

def table9 : RTree → List ℕ
  | .node [.node [], .node [], .node [], .node [], .node [], .node [], .node [], .node []] => [0, 1, 2, 3, 4, 5, 6, 7, 8]
  | .node [.node [], .node [], .node [], .node [], .node [], .node [], .node [.node []]] => [0, 3, 4, 5, 6, 7, 8, 2, 1]
  | .node [.node [], .node [], .node [], .node [], .node [], .node [.node [], .node []]] => [0, 4, 5, 6, 7, 8, 3, 1, 2]
  | .node [.node [], .node [], .node [], .node [], .node [], .node [.node [.node []]]] => [0, 4, 5, 6, 7, 8, 3, 1, 2]
  | .node [.node [], .node [], .node [], .node [], .node [.node []], .node [.node []]] => [0, 4, 6, 7, 8, 1, 3, 5, 2]
  | .node [.node [], .node [], .node [], .node [], .node [.node [], .node [], .node []]] => [0, 5, 6, 7, 8, 4, 1, 2, 3]
  | .node [.node [], .node [], .node [], .node [], .node [.node [], .node [.node []]]] => [0, 5, 6, 7, 8, 4, 1, 2, 3]
  | .node [.node [], .node [], .node [], .node [], .node [.node [.node [], .node []]]] => [0, 5, 6, 7, 8, 4, 1, 2, 3]
  | .node [.node [], .node [], .node [], .node [], .node [.node [.node [.node []]]]] => [0, 5, 6, 7, 8, 4, 1, 3, 2]
  | .node [.node [], .node [], .node [], .node [.node []], .node [.node [], .node []]] => [0, 5, 7, 8, 6, 2, 1, 3, 4]
  | .node [.node [], .node [], .node [], .node [.node []], .node [.node [.node []]]] => [0, 3, 6, 8, 1, 5, 7, 2, 4]
  | .node [.node [], .node [], .node [], .node [.node [], .node [], .node [], .node []]] => [4, 1, 2, 3, 0, 5, 6, 7, 8]
  | .node [.node [], .node [], .node [], .node [.node [], .node [], .node [.node []]]] => [0, 6, 7, 8, 5, 2, 4, 1, 3]
  | .node [.node [], .node [], .node [], .node [.node [], .node [.node [], .node []]]] => [0, 6, 7, 8, 5, 3, 1, 2, 4]
  | .node [.node [], .node [], .node [], .node [.node [], .node [.node [.node []]]]] => [0, 6, 7, 8, 5, 2, 1, 3, 4]
  | .node [.node [], .node [], .node [], .node [.node [.node []], .node [.node []]]] => [0, 6, 7, 8, 5, 1, 4, 3, 2]
  | .node [.node [], .node [], .node [], .node [.node [.node [], .node [], .node []]]] => [0, 6, 7, 8, 5, 1, 2, 3, 4]
  | .node [.node [], .node [], .node [], .node [.node [.node [], .node [.node []]]]] => [0, 6, 7, 8, 5, 1, 4, 3, 2]
  | .node [.node [], .node [], .node [], .node [.node [.node [.node [], .node []]]]] => [0, 5, 7, 8, 6, 2, 1, 3, 4]
  | .node [.node [], .node [], .node [], .node [.node [.node [.node [.node []]]]]] => [0, 6, 7, 8, 5, 1, 4, 2, 3]
  | .node [.node [], .node [], .node [.node []], .node [.node []], .node [.node []]] => [0, 4, 7, 1, 6, 3, 5, 8, 2]
  | .node [.node [], .node [], .node [.node []], .node [.node [], .node [], .node []]] => [0, 6, 8, 7, 2, 1, 3, 4, 5]
  | .node [.node [], .node [], .node [.node []], .node [.node [], .node [.node []]]] => [0, 6, 8, 7, 2, 1, 4, 5, 3]
  | .node [.node [], .node [], .node [.node []], .node [.node [.node [], .node []]]] => [0, 7, 8, 2, 3, 6, 1, 4, 5]
  | .node [.node [], .node [], .node [.node []], .node [.node [.node [.node []]]]] => [0, 4, 7, 1, 6, 8, 2, 5, 3]
  | .node [.node [], .node [], .node [.node [], .node []], .node [.node [], .node []]] => [0, 6, 8, 1, 3, 5, 7, 2, 4]
  | .node [.node [], .node [], .node [.node [], .node []], .node [.node [.node []]]] => [0, 3, 7, 1, 5, 6, 8, 2, 4]
  | .node [.node [], .node [], .node [.node [.node []]], .node [.node [.node []]]] => [0, 4, 5, 2, 3, 6, 8, 1, 7]
  | .node [.node [], .node [.node []], .node [.node []], .node [.node [], .node []]] => [0, 6, 4, 3, 8, 1, 2, 5, 7]
  | .node [.node [], .node [.node []], .node [.node []], .node [.node [.node []]]] => [0, 7, 1, 4, 5, 3, 8, 2, 6]
  | .node [.node [.node []], .node [.node []], .node [.node []], .node [.node []]] => [0, 1, 4, 6, 2, 7, 5, 8, 3]
  | _ => []

def table10 : RTree → List ℕ
  | .node [.node [], .node [], .node [], .node [], .node [], .node [], .node [], .node [], .node []] => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  | .node [.node [], .node [], .node [], .node [], .node [], .node [], .node [], .node [.node []]] => [0, 3, 4, 5, 6, 7, 8, 9, 2, 1]
  | .node [.node [], .node [], .node [], .node [], .node [], .node [], .node [.node [], .node []]] => [0, 4, 5, 6, 7, 8, 9, 3, 1, 2]
  | .node [.node [], .node [], .node [], .node [], .node [], .node [], .node [.node [.node []]]] => [0, 4, 5, 6, 7, 8, 9, 3, 1, 2]
  | .node [.node [], .node [], .node [], .node [], .node [], .node [.node []], .node [.node []]] => [0, 4, 6, 7, 8, 9, 1, 3, 5, 2]
  | .node [.node [], .node [], .node [], .node [], .node [], .node [.node [], .node [], .node []]] => [0, 5, 6, 7, 8, 9, 4, 1, 2, 3]
  | .node [.node [], .node [], .node [], .node [], .node [], .node [.node [], .node [.node []]]] => [0, 5, 6, 7, 8, 9, 4, 1, 2, 3]
  | .node [.node [], .node [], .node [], .node [], .node [], .node [.node [.node [], .node []]]] => [0, 5, 6, 7, 8, 9, 4, 1, 2, 3]
  | .node [.node [], .node [], .node [], .node [], .node [], .node [.node [.node [.node []]]]] => [0, 5, 6, 7, 8, 9, 4, 1, 3, 2]
  | .node [.node [], .node [], .node [], .node [], .node [.node []], .node [.node [], .node []]] => [0, 5, 7, 8, 9, 6, 2, 1, 3, 4]
  | .node [.node [], .node [], .node [], .node [], .node [.node []], .node [.node [.node []]]] => [0, 3, 6, 8, 9, 1, 5, 7, 2, 4]
  | .node [.node [], .node [], .node [], .node [], .node [.node [], .node [], .node [], .node []]] => [0, 6, 7, 8, 9, 5, 1, 2, 3, 4]
  | .node [.node [], .node [], .node [], .node [], .node [.node [], .node [], .node [.node []]]] => [0, 6, 7, 8, 9, 5, 2, 4, 1, 3]
  | .node [.node [], .node [], .node [], .node [], .node [.node [], .node [.node [], .node []]]] => [0, 6, 7, 8, 9, 5, 3, 1, 2, 4]
  | .node [.node [], .node [], .node [], .node [], .node [.node [], .node [.node [.node []]]]] => [0, 6, 7, 8, 9, 5, 2, 1, 3, 4]
  | .node [.node [], .node [], .node [], .node [], .node [.node [.node []], .node [.node []]]] => [0, 6, 7, 8, 9, 5, 1, 4, 3, 2]
  | .node [.node [], .node [], .node [], .node [], .node [.node [.node [], .node [], .node []]]] => [0, 6, 7, 8, 9, 5, 1, 2, 3, 4]
  | .node [.node [], .node [], .node [], .node [], .node [.node [.node [], .node [.node []]]]] => [0, 6, 7, 8, 9, 5, 1, 4, 3, 2]
  | .node [.node [], .node [], .node [], .node [], .node [.node [.node [.node [], .node []]]]] => [0, 5, 7, 8, 9, 6, 2, 1, 3, 4]
  | .node [.node [], .node [], .node [], .node [], .node [.node [.node [.node [.node []]]]]] => [0, 6, 7, 8, 9, 5, 1, 4, 2, 3]
  | .node [.node [], .node [], .node [], .node [.node []], .node [.node []], .node [.node []]] => [0, 4, 7, 8, 1, 6, 2, 5, 9, 3]
  | .node [.node [], .node [], .node [], .node [.node []], .node [.node [], .node [], .node []]] => [0, 6, 8, 9, 7, 2, 1, 3, 4, 5]
  | .node [.node [], .node [], .node [], .node [.node []], .node [.node [], .node [.node []]]] => [0, 6, 8, 9, 7, 2, 1, 4, 5, 3]
  | .node [.node [], .node [], .node [], .node [.node []], .node [.node [.node [], .node []]]] => [0, 7, 8, 9, 2, 3, 6, 1, 4, 5]
  | .node [.node [], .node [], .node [], .node [.node []], .node [.node [.node [.node []]]]] => [0, 4, 7, 9, 1, 6, 8, 2, 5, 3]
  | .node [.node [], .node [], .node [], .node [.node [], .node []], .node [.node [], .node []]] => [0, 6, 8, 9, 1, 3, 5, 7, 2, 4]
  | .node [.node [], .node [], .node [], .node [.node [], .node []], .node [.node [.node []]]] => [0, 3, 7, 9, 1, 5, 6, 8, 2, 4]
  | .node [.node [], .node [], .node [], .node [.node [.node []]], .node [.node [.node []]]] => [0, 4, 5, 9, 2, 3, 6, 8, 1, 7]
  | .node [.node [], .node [], .node [], .node [.node [], .node [], .node [], .node [], .node []]] => [4, 1, 2, 3, 0, 5, 6, 7, 8, 9]
  | .node [.node [], .node [], .node [], .node [.node [], .node [], .node [], .node [.node []]]] => [1, 3, 4, 5, 0, 6, 8, 9, 7, 2]
  | .node [.node [], .node [], .node [], .node [.node [], .node [], .node [.node [], .node []]]] => [0, 7, 8, 9, 6, 2, 5, 1, 3, 4]
  | .node [.node [], .node [], .node [], .node [.node [], .node [], .node [.node [.node []]]]] => [0, 7, 8, 9, 6, 1, 3, 2, 4, 5]
  | .node [.node [], .node [], .node [], .node [.node [], .node [.node []], .node [.node []]]] => [0, 7, 8, 9, 6, 4, 1, 5, 3, 2]
  | .node [.node [], .node [], .node [], .node [.node [], .node [.node [], .node [], .node []]]] => [0, 7, 8, 9, 6, 1, 2, 3, 4, 5]
  | .node [.node [], .node [], .node [], .node [.node [], .node [.node [], .node [.node []]]]] => [0, 7, 8, 9, 6, 3, 1, 5, 2, 4]
  | .node [.node [], .node [], .node [], .node [.node [], .node [.node [.node [], .node []]]]] => [0, 7, 8, 9, 6, 1, 2, 5, 3, 4]
  | .node [.node [], .node [], .node [], .node [.node [], .node [.node [.node [.node []]]]]] => [0, 7, 8, 9, 6, 2, 1, 4, 3, 5]
  | .node [.node [], .node [], .node [], .node [.node [.node []], .node [.node [], .node []]]] => [0, 2, 8, 9, 7, 4, 3, 1, 5, 6]
  | .node [.node [], .node [], .node [], .node [.node [.node []], .node [.node [.node []]]]] => [0, 7, 8, 9, 6, 1, 4, 2, 3, 5]
  | .node [.node [], .node [], .node [], .node [.node [.node [], .node [], .node [], .node []]]] => [1, 2, 3, 4, 5, 0, 6, 7, 8, 9]
  | .node [.node [], .node [], .node [], .node [.node [.node [], .node [], .node [.node []]]]] => [0, 7, 8, 9, 6, 1, 4, 5, 3, 2]
  | .node [.node [], .node [], .node [], .node [.node [.node [], .node [.node [], .node []]]]] => [0, 3, 5, 9, 8, 1, 7, 2, 4, 6]
  | .node [.node [], .node [], .node [], .node [.node [.node [], .node [.node [.node []]]]]] => [0, 7, 8, 9, 6, 1, 5, 4, 2, 3]
  | .node [.node [], .node [], .node [], .node [.node [.node [.node []], .node [.node []]]]] => [0, 7, 8, 9, 6, 1, 3, 4, 5, 2]
  | .node [.node [], .node [], .node [], .node [.node [.node [.node [], .node [], .node []]]]] => [0, 6, 8, 9, 7, 2, 1, 3, 4, 5]
  | .node [.node [], .node [], .node [], .node [.node [.node [.node [], .node [.node []]]]]] => [0, 6, 8, 9, 7, 2, 1, 4, 5, 3]
  | .node [.node [], .node [], .node [], .node [.node [.node [.node [.node [], .node []]]]]] => [0, 6, 8, 9, 7, 2, 3, 1, 4, 5]
  | .node [.node [], .node [], .node [], .node [.node [.node [.node [.node [.node []]]]]]] => [0, 7, 8, 9, 6, 1, 5, 2, 4, 3]
  | .node [.node [], .node [], .node [.node []], .node [.node []], .node [.node [], .node []]] => [0, 4, 8, 3, 5, 9, 2, 1, 6, 7]
  | .node [.node [], .node [], .node [.node []], .node [.node []], .node [.node [.node []]]] => [0, 7, 9, 1, 4, 5, 3, 8, 2, 6]
  | .node [.node [], .node [], .node [.node []], .node [.node [], .node [], .node [], .node []]] => [5, 2, 4, 1, 3, 0, 6, 7, 8, 9]
  | .node [.node [], .node [], .node [.node []], .node [.node [], .node [], .node [.node []]]] => [0, 7, 9, 8, 2, 1, 4, 6, 5, 3]
  | .node [.node [], .node [], .node [.node []], .node [.node [], .node [.node [], .node []]]] => [0, 7, 9, 8, 2, 1, 5, 6, 3, 4]
  | .node [.node [], .node [], .node [.node []], .node [.node [], .node [.node [.node []]]]] => [0, 7, 8, 9, 3, 1, 6, 5, 2, 4]
  | .node [.node [], .node [], .node [.node []], .node [.node [.node []], .node [.node []]]] => [0, 5, 8, 9, 2, 1, 4, 6, 7, 3]
  | .node [.node [], .node [], .node [.node []], .node [.node [.node [], .node [], .node []]]] => [0, 8, 9, 2, 3, 7, 1, 4, 5, 6]
  | .node [.node [], .node [], .node [.node []], .node [.node [.node [], .node [.node []]]]] => [0, 5, 9, 2, 6, 8, 1, 7, 4, 3]
  | .node [.node [], .node [], .node [.node []], .node [.node [.node [.node [], .node []]]]] => [0, 4, 8, 3, 5, 9, 2, 1, 6, 7]
  | .node [.node [], .node [], .node [.node []], .node [.node [.node [.node [.node []]]]]] => [0, 6, 8, 1, 4, 9, 2, 7, 3, 5]
  | .node [.node [], .node [], .node [.node [], .node []], .node [.node [], .node [], .node []]] => [0, 6, 9, 8, 1, 4, 2, 3, 5, 7]
  | .node [.node [], .node [], .node [.node [], .node []], .node [.node [], .node [.node []]]] => [0, 7, 9, 1, 3, 6, 8, 4, 2, 5]
  | .node [.node [], .node [], .node [.node [], .node []], .node [.node [.node [], .node []]]] => [0, 4, 9, 2, 3, 5, 8, 1, 6, 7]
  | .node [.node [], .node [], .node [.node [], .node []], .node [.node [.node [.node []]]]] => [0, 4, 8, 1, 6, 7, 9, 2, 5, 3]
  | .node [.node [], .node [], .node [.node [.node []]], .node [.node [], .node [], .node []]] => [0, 3, 8, 9, 2, 4, 1, 5, 6, 7]
  | .node [.node [], .node [], .node [.node [.node []]], .node [.node [], .node [.node []]]] => [0, 7, 9, 8, 2, 4, 1, 5, 6, 3]
  | .node [.node [], .node [], .node [.node [.node []]], .node [.node [.node [], .node []]]] => [0, 4, 5, 2, 3, 6, 9, 1, 7, 8]
  | .node [.node [], .node [], .node [.node [.node []]], .node [.node [.node [.node []]]]] => [0, 6, 8, 1, 5, 3, 9, 2, 7, 4]
  | .node [.node [], .node [.node []], .node [.node []], .node [.node []], .node [.node []]] => [0, 7, 1, 6, 2, 5, 8, 4, 9, 3]
  | .node [.node [], .node [.node []], .node [.node []], .node [.node [], .node [], .node []]] => [0, 9, 7, 4, 8, 2, 1, 3, 5, 6]
  | .node [.node [], .node [.node []], .node [.node []], .node [.node [], .node [.node []]]] => [0, 9, 7, 4, 8, 2, 1, 6, 5, 3]
  | .node [.node [], .node [.node []], .node [.node []], .node [.node [.node [], .node []]]] => [0, 5, 2, 6, 3, 4, 9, 1, 7, 8]
  | .node [.node [], .node [.node []], .node [.node []], .node [.node [.node [.node []]]]] => [0, 8, 1, 5, 7, 2, 9, 3, 6, 4]
  | .node [.node [], .node [.node []], .node [.node [], .node []], .node [.node [], .node []]] => [0, 9, 8, 2, 1, 4, 6, 7, 3, 5]
  | .node [.node [], .node [.node []], .node [.node [], .node []], .node [.node [.node []]]] => [0, 8, 5, 3, 1, 4, 7, 9, 2, 6]
  | .node [.node [], .node [.node []], .node [.node [.node []]], .node [.node [.node []]]] => [0, 8, 1, 4, 7, 2, 6, 9, 3, 5]
  | .node [.node [.node []], .node [.node []], .node [.node []], .node [.node [], .node []]] => [0, 3, 5, 8, 4, 9, 2, 1, 6, 7]
  | .node [.node [.node []], .node [.node []], .node [.node []], .node [.node [.node []]]] => [0, 1, 7, 4, 6, 8, 3, 9, 2, 5]
  | _ => []

def gracefulTable (t : RTree) : List ℕ :=
  match t.size with
  | 5 => table5 t
  | 6 => table6 t
  | 7 => table7 t
  | 8 => table8 t
  | 9 => table9 t
  | 10 => table10 t
  | _ => []

def nodupNat : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && nodupNat xs

lemma nodup_of_nodupNat {l : List ℕ} (h : nodupNat l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩

def absDiff (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b

def checkGraceful (t : RTree) : Bool :=
  let L := gracefulTable t
  let sz := t.size
  let es := RTree.edges 0 t
  (L.length == sz) &&
  L.all (fun x => decide (x < sz)) &&
  nodupNat L &&
  nodupNat (es.map fun p => absDiff (L.getD p.1 0) (L.getD p.2 0)) &&
  es.all (fun p => decide (p.1 < p.2))

def genForest : ℕ → ℕ → List RTree → List (List RTree)
  | 0, rem, _ => if rem == 0 then [[]] else []
  | fuel + 1, rem, pool =>
    if rem == 0 then [[]]
    else
      match pool with
      | [] => []
      | t :: rest =>
        let withT :=
          if t.size ≤ rem then
            (genForest fuel (rem - t.size) (t :: rest)).map (t :: ·)
          else []
        let withoutT := genForest fuel rem rest
        withT ++ withoutT

def strictSorted (le : RTree → RTree → Bool) : List RTree → Bool
  | [] => true
  | p :: ps => ps.all (fun x => le p x && !(le x p)) && strictSorted le ps

def pool1 : List RTree := [.node []]
def trees2 : List RTree := (genForest 10 1 pool1).map .node
def pool2 : List RTree := pool1 ++ trees2
def trees3 : List RTree := (genForest 10 2 pool2).map .node
def pool3 : List RTree := pool2 ++ trees3
def trees4 : List RTree := (genForest 15 3 pool3).map .node
def pool4 : List RTree := pool3 ++ trees4
def trees5 : List RTree := (genForest 20 4 pool4).map .node
def pool5 : List RTree := pool4 ++ trees5
def trees6 : List RTree := (genForest 30 5 pool5).map .node
def pool6 : List RTree := pool5 ++ trees6

def deg4TreesOf (N : ℕ) : List RTree :=
  ((genForest 50 (N - 1) pool6).filter (fun cs => decide (4 ≤ cs.length))).map .node

private theorem pools_meta_ok :
    strictSorted RTree.le pool1 = true ∧
    strictSorted RTree.le pool2 = true ∧
    strictSorted RTree.le pool3 = true ∧
    strictSorted RTree.le pool4 = true ∧
    strictSorted RTree.le pool5 = true ∧
    strictSorted RTree.le pool6 = true ∧
    pool1.length ≤ 1 ∧ pool2.length ≤ 2 ∧ pool3.length ≤ 4 ∧
    pool4.length ≤ 8 ∧ pool5.length ≤ 17 ∧ pool6.length ≤ 37 := by
  decide

private theorem deg4_graceful_5 : (deg4TreesOf 5).all checkGraceful = true := by decide
private theorem deg4_graceful_6 : (deg4TreesOf 6).all checkGraceful = true := by decide
private theorem deg4_graceful_7 : (deg4TreesOf 7).all checkGraceful = true := by decide
private theorem deg4_graceful_8 : (deg4TreesOf 8).all checkGraceful = true := by decide
private theorem deg4_graceful_9 : (deg4TreesOf 9).all checkGraceful = true := by decide
private theorem deg4_graceful_10 : (deg4TreesOf 10).all checkGraceful = true := by decide

private lemma mem_genForest : ∀ (fuel : ℕ) (L pool : List RTree),
    strictSorted RTree.le pool = true →
    (∀ t ∈ L, t ∈ pool) →
    L.Pairwise (fun a b => RTree.le a b = true) →
    L.length + pool.length ≤ fuel →
    L ∈ genForest fuel (RTree.listSize L) pool := by
  intro fuel
  induction fuel with
  | zero =>
    intro L pool _ _ _ hlen
    cases L with
    | nil => simp [genForest, RTree.listSize]
    | cons _ _ => simp at hlen
  | succ f ih =>
    intro L pool hss hmem hpw hlen
    cases L with
    | nil => simp [genForest, RTree.listSize]
    | cons a as =>
      have ha_pos : 1 ≤ a.size := RTree.size_pos a
      have hsz_ne : RTree.listSize (a :: as) ≠ 0 := by simp [RTree.listSize]; omega
      cases pool with
      | nil =>
        have := hmem a (by simp)
        simp at this
      | cons p ps =>
        simp only [strictSorted, Bool.and_eq_true, List.all_eq_true,
          Bool.not_eq_true'] at hss
        rcases hss with ⟨hhead, hss_ps⟩
        simp only [genForest, beq_iff_eq, hsz_ne, ↓reduceIte, List.mem_append]
        by_cases hap : a = p
        · subst hap
          left
          have hle_sz : a.size ≤ RTree.listSize (a :: as) := by simp [RTree.listSize]
          rw [if_pos hle_sz, List.mem_map]
          have hsub : RTree.listSize (a :: as) - a.size = RTree.listSize as := by
            simp [RTree.listSize]
          rw [hsub]
          refine ⟨as, ih as (a :: ps) ?_ (fun t ht => hmem t (by simp [ht]))
            (List.pairwise_cons.mp hpw).2 (by simp at hlen ⊢; omega), rfl⟩
          simp only [strictSorted, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
          exact ⟨hhead, hss_ps⟩
        · right
          have hmem_ps : ∀ t ∈ a :: as, t ∈ ps := by
            intro t ht
            have ht_in := hmem t ht
            simp only [List.mem_cons] at ht_in
            rcases ht_in with rfl | hps
            · exfalso
              simp only [List.mem_cons] at ht
              rcases ht with hEq | ht_as
              · exact hap hEq.symm
              · have ha_ps : a ∈ ps := by
                  have h0 := hmem a (by simp)
                  simp only [List.mem_cons] at h0
                  exact h0.resolve_left hap
                have h_le : RTree.le a t = true := (List.pairwise_cons.mp hpw).1 t ht_as
                have h_nle : RTree.le a t = false := (hhead a ha_ps).2
                rw [h_le] at h_nle
                exact Bool.noConfusion h_nle
            · exact hps
          exact ih (a :: as) ps hss_ps hmem_ps hpw (by simp at hlen ⊢; omega)

private def poolOf : ℕ → List RTree
  | 1 => pool1
  | 2 => pool2
  | 3 => pool3
  | 4 => pool4
  | 5 => pool5
  | _ => pool6

private lemma poolOf_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 6) :
    ∀ t ∈ poolOf a, t ∈ poolOf b := by
  intro t ht
  have ha6 : a ≤ 6 := le_trans hab hb
  interval_cases a <;> interval_cases b
  all_goals first
    | exact ht
    | exact List.mem_append_left _ ht
    | exact List.mem_append_left _ (List.mem_append_left _ ht)
    | exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ht))
    | exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ht)))
    | exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ht))))

private lemma mem_poolOf_of_canon : ∀ (k : ℕ) (t : RTree),
    t.Canon → t.size = k → 1 ≤ k → k ≤ 6 → t ∈ poolOf k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro t hcan hsz hk1 hk6
    cases t with
    | node cs =>
      have hlistSz : RTree.listSize cs = k - 1 := by simp [RTree.size] at hsz; omega
      have hcs_len : cs.length ≤ k - 1 := by
        have := RTree.length_le_listSize cs; omega
      have hpw := hcan.1
      have hlc := hcan.2
      interval_cases k
      · cases cs with
        | nil => simp [poolOf, pool1]
        | cons c rest =>
          have := RTree.size_pos c
          simp [RTree.listSize] at hlistSz
          omega
      · have hmem : ∀ c ∈ cs, c ∈ pool1 := by
          intro c hc
          have hcb := RTree.mem_size_bound hc
          have hcs_pos : 1 ≤ cs.length := List.length_pos_of_mem hc
          have hcpos := RTree.size_pos c
          have hcin := ih c.size (by omega) c (RTree.canon_of_mem_listCanon hlc hc) rfl hcpos (by omega)
          exact poolOf_mono (b := 1) hcpos (by omega) (by omega) c hcin
        have hg := mem_genForest 10 cs pool1 pools_meta_ok.1 hmem hpw
          (by have := pools_meta_ok.2.2.2.2.2.2.1; omega)
        rw [hlistSz] at hg
        exact List.mem_append_right _ (List.mem_map.mpr ⟨cs, hg, rfl⟩)
      · have hmem : ∀ c ∈ cs, c ∈ pool2 := by
          intro c hc
          have hcb := RTree.mem_size_bound hc
          have hcs_pos : 1 ≤ cs.length := List.length_pos_of_mem hc
          have hcpos := RTree.size_pos c
          have hcin := ih c.size (by omega) c (RTree.canon_of_mem_listCanon hlc hc) rfl hcpos (by omega)
          exact poolOf_mono (b := 2) hcpos (by omega) (by omega) c hcin
        have hg := mem_genForest 10 cs pool2 pools_meta_ok.2.1 hmem hpw
          (by have := pools_meta_ok.2.2.2.2.2.2.2.1; omega)
        rw [hlistSz] at hg
        exact List.mem_append_right _ (List.mem_map.mpr ⟨cs, hg, rfl⟩)
      · have hmem : ∀ c ∈ cs, c ∈ pool3 := by
          intro c hc
          have hcb := RTree.mem_size_bound hc
          have hcs_pos : 1 ≤ cs.length := List.length_pos_of_mem hc
          have hcpos := RTree.size_pos c
          have hcin := ih c.size (by omega) c (RTree.canon_of_mem_listCanon hlc hc) rfl hcpos (by omega)
          exact poolOf_mono (b := 3) hcpos (by omega) (by omega) c hcin
        have hg := mem_genForest 15 cs pool3 pools_meta_ok.2.2.1 hmem hpw
          (by have := pools_meta_ok.2.2.2.2.2.2.2.2.1; omega)
        rw [hlistSz] at hg
        exact List.mem_append_right _ (List.mem_map.mpr ⟨cs, hg, rfl⟩)
      · have hmem : ∀ c ∈ cs, c ∈ pool4 := by
          intro c hc
          have hcb := RTree.mem_size_bound hc
          have hcs_pos : 1 ≤ cs.length := List.length_pos_of_mem hc
          have hcpos := RTree.size_pos c
          have hcin := ih c.size (by omega) c (RTree.canon_of_mem_listCanon hlc hc) rfl hcpos (by omega)
          exact poolOf_mono (b := 4) hcpos (by omega) (by omega) c hcin
        have hg := mem_genForest 20 cs pool4 pools_meta_ok.2.2.2.1 hmem hpw
          (by have := pools_meta_ok.2.2.2.2.2.2.2.2.2.1; omega)
        rw [hlistSz] at hg
        exact List.mem_append_right _ (List.mem_map.mpr ⟨cs, hg, rfl⟩)
      · have hmem : ∀ c ∈ cs, c ∈ pool5 := by
          intro c hc
          have hcb := RTree.mem_size_bound hc
          have hcs_pos : 1 ≤ cs.length := List.length_pos_of_mem hc
          have hcpos := RTree.size_pos c
          have hcin := ih c.size (by omega) c (RTree.canon_of_mem_listCanon hlc hc) rfl hcpos (by omega)
          exact poolOf_mono (b := 5) hcpos (by omega) (by omega) c hcin
        have hg := mem_genForest 30 cs pool5 pools_meta_ok.2.2.2.2.1 hmem hpw
          (by have := pools_meta_ok.2.2.2.2.2.2.2.2.2.2.1; omega)
        rw [hlistSz] at hg
        exact List.mem_append_right _ (List.mem_map.mpr ⟨cs, hg, rfl⟩)

private lemma checkGraceful_of_deg4 {cs : List RTree}
    (hcan : (RTree.node cs).Canon) (hdeg : 4 ≤ cs.length)
    (hlo : 5 ≤ (RTree.node cs).size) (hhi : (RTree.node cs).size ≤ 10) :
    checkGraceful (.node cs) = true := by
  have hlistSz : RTree.listSize cs = (RTree.node cs).size - 1 := by simp [RTree.size]
  have hcs_len : cs.length ≤ 9 := by
    have := RTree.length_le_listSize cs; omega
  have hmem6 : ∀ c ∈ cs, c ∈ pool6 := by
    intro c hc
    have hcb := RTree.mem_size_bound hc
    have hcpos := RTree.size_pos c
    have hcin := mem_poolOf_of_canon c.size c (RTree.canon_of_mem_listCanon hcan.2 hc) rfl hcpos (by omega)
    exact poolOf_mono (b := 6) hcpos (by omega) (by omega) c hcin
  have hg := mem_genForest 50 cs pool6 pools_meta_ok.2.2.2.2.2.1 hmem6 hcan.1
    (by have := pools_meta_ok.2.2.2.2.2.2.2.2.2.2.2; omega)
  rw [hlistSz] at hg
  have hmemN : RTree.node cs ∈ deg4TreesOf (RTree.node cs).size := by
    simp only [deg4TreesOf, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨cs, ⟨hg, hdeg⟩, rfl⟩
  have hsz : ∃ N, N = (RTree.node cs).size := ⟨_, rfl⟩
  rcases hsz with ⟨N, hN⟩
  rw [← hN] at hlo hhi hmemN
  interval_cases N
  · exact List.all_eq_true.mp deg4_graceful_5 _ hmemN
  · exact List.all_eq_true.mp deg4_graceful_6 _ hmemN
  · exact List.all_eq_true.mp deg4_graceful_7 _ hmemN
  · exact List.all_eq_true.mp deg4_graceful_8 _ hmemN
  · exact List.all_eq_true.mp deg4_graceful_9 _ hmemN
  · exact List.all_eq_true.mp deg4_graceful_10 _ hmemN

private lemma fin_sub_val_cases {n : ℕ} (a b : Fin (2 * n + 1)) (ha : a.val ≤ n) (hb : b.val ≤ n)
    (hne : a.val ≠ b.val) :
    (a.val < b.val ∧ (b - a).val = b.val - a.val ∧ (b - a).val ≤ n) ∨
    (b.val < a.val ∧ (b - a).val = (2 * n + 1) - (a.val - b.val) ∧ n < (b - a).val) := by
  have hsub : (b - a).val = (2 * n + 1 - a.val + b.val) % (2 * n + 1) := Fin.val_sub b a
  by_cases hlt : a.val < b.val
  · left
    have hval : (b - a).val = b.val - a.val := by
      rw [hsub]
      have : 2 * n + 1 - a.val + b.val = (b.val - a.val) + (2 * n + 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hlt, hval, by omega⟩
  · right
    have hgt : b.val < a.val := by omega
    have hval : (b - a).val = (2 * n + 1) - (a.val - b.val) := by
      rw [hsub, Nat.mod_eq_of_lt (by omega)]; omega
    exact ⟨hgt, hval, by omega⟩

private lemma labeling_of_checkGraceful (t : RTree) (n : ℕ) (hsz : t.size = n + 1)
    (hchk : checkGraceful t = true) :
    ∃ e : Fin (n + 1) ↪ Fin (2 * n + 1),
      ∀ i₁ j₁ i₂ j₂ : Fin (n + 1),
        ((i₁.val, j₁.val) ∈ RTree.edges 0 t ∨ (j₁.val, i₁.val) ∈ RTree.edges 0 t) →
        ((i₂.val, j₂.val) ∈ RTree.edges 0 t ∨ (j₂.val, i₂.val) ∈ RTree.edges 0 t) →
        e j₁ - e i₁ = e j₂ - e i₂ → i₁ = i₂ ∧ j₁ = j₂ := by
  unfold checkGraceful at hchk
  rw [hsz] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hlen, hlt⟩, hndL⟩, hndD⟩, hlt_es⟩ := hchk
  have hL_nodup : (gracefulTable t).Nodup := nodup_of_nodupNat hndL
  have hD_nodup : ((RTree.edges 0 t).map fun p =>
      absDiff ((gracefulTable t).getD p.1 0) ((gracefulTable t).getD p.2 0)).Nodup :=
    nodup_of_nodupNat hndD
  have hget : ∀ i : Fin (n + 1),
      (gracefulTable t).getD i.val 0 = (gracefulTable t)[i.val]'(by omega) := fun i => by
    simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i.val < (gracefulTable t).length by omega)]
  have hbound : ∀ i : Fin (n + 1), (gracefulTable t).getD i.val 0 < n + 1 := fun i => by
    rw [hget i]
    exact hlt _ (List.getElem_mem _)
  have hinj : Function.Injective (fun i : Fin (n + 1) => (gracefulTable t).getD i.val 0) := by
    intro i j hij
    dsimp only at hij
    rw [hget i, hget j] at hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp hij)
  let e : Fin (n + 1) ↪ Fin (2 * n + 1) :=
    ⟨fun i => ⟨(gracefulTable t).getD i.val 0, by have := hbound i; omega⟩, fun i j hij =>
      hinj (congrArg Fin.val hij)⟩
  refine ⟨e, fun i₁ j₁ i₂ j₂ h1 h2 heq => ?_⟩
  have hne1 : i₁ ≠ j₁ := by
    rintro rfl
    rcases h1 with h | h <;> exact Nat.lt_irrefl _ (hlt_es _ h)
  have hne2 : i₂ ≠ j₂ := by
    rintro rfl
    rcases h2 with h | h <;> exact Nat.lt_irrefl _ (hlt_es _ h)
  have hvne1 : (e i₁).val ≠ (e j₁).val := fun h => hne1 (e.injective (Fin.ext h))
  have hvne2 : (e i₂).val ≠ (e j₂).val := fun h => hne2 (e.injective (Fin.ext h))
  have hc1 := fin_sub_val_cases (e i₁) (e j₁) (Nat.lt_succ_iff.mp (hbound i₁))
    (Nat.lt_succ_iff.mp (hbound j₁)) hvne1
  have hc2 := fin_sub_val_cases (e i₂) (e j₂) (Nat.lt_succ_iff.mp (hbound i₂))
    (Nat.lt_succ_iff.mp (hbound j₂)) hvne2
  have hval : (e j₁ - e i₁).val = (e j₂ - e i₂).val := congrArg Fin.val heq
  have hdiff_eq : absDiff ((gracefulTable t).getD i₁.val 0) ((gracefulTable t).getD j₁.val 0) =
      absDiff ((gracefulTable t).getD i₂.val 0) ((gracefulTable t).getD j₂.val 0) ∧
      ((e i₁).val < (e j₁).val ↔ (e i₂).val < (e j₂).val) := by
    rcases hc1 with ⟨h1l, h1v, h1le⟩ | ⟨h1g, h1v, h1gt⟩ <;>
    rcases hc2 with ⟨h2l, h2v, h2le⟩ | ⟨h2g, h2v, h2gt⟩
    · refine ⟨?_, ⟨fun _ => h2l, fun _ => h1l⟩⟩
      change absDiff (e i₁).val (e j₁).val = absDiff (e i₂).val (e j₂).val
      unfold absDiff
      rw [if_pos (Nat.le_of_lt h1l), if_pos (Nat.le_of_lt h2l)]
      omega
    · omega
    · omega
    · refine ⟨?_, ⟨fun h => by omega, fun h => by omega⟩⟩
      change absDiff (e i₁).val (e j₁).val = absDiff (e i₂).val (e j₂).val
      unfold absDiff
      rw [if_neg (Nat.not_le.mpr h1g), if_neg (Nat.not_le.mpr h2g)]
      omega
  have habs_comm : ∀ a b, absDiff a b = absDiff b a := fun a b => by
    unfold absDiff; split_ifs <;> omega
  let p1 : ℕ × ℕ := if (i₁.val, j₁.val) ∈ RTree.edges 0 t then (i₁.val, j₁.val) else (j₁.val, i₁.val)
  let p2 : ℕ × ℕ := if (i₂.val, j₂.val) ∈ RTree.edges 0 t then (i₂.val, j₂.val) else (j₂.val, i₂.val)
  have hp1 : p1 ∈ RTree.edges 0 t := by
    dsimp [p1]; split_ifs with h
    · exact h
    · exact h1.resolve_left h
  have hp2 : p2 ∈ RTree.edges 0 t := by
    dsimp [p2]; split_ifs with h
    · exact h
    · exact h2.resolve_left h
  have hp_diff : absDiff ((gracefulTable t).getD p1.1 0) ((gracefulTable t).getD p1.2 0) =
      absDiff ((gracefulTable t).getD p2.1 0) ((gracefulTable t).getD p2.2 0) := by
    have h1d : absDiff ((gracefulTable t).getD p1.1 0) ((gracefulTable t).getD p1.2 0) =
        absDiff ((gracefulTable t).getD i₁.val 0) ((gracefulTable t).getD j₁.val 0) := by
      dsimp [p1]; split_ifs
      · rfl
      · exact habs_comm _ _
    have h2d : absDiff ((gracefulTable t).getD p2.1 0) ((gracefulTable t).getD p2.2 0) =
        absDiff ((gracefulTable t).getD i₂.val 0) ((gracefulTable t).getD j₂.val 0) := by
      dsimp [p2]; split_ifs
      · rfl
      · exact habs_comm _ _
    rw [h1d, h2d, hdiff_eq.1]
  have hp_eq : p1 = p2 := (List.nodup_map_iff_inj_on hD_nodup.of_map).mp hD_nodup p1 hp1 p2 hp2 hp_diff
  have hpair : (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂) := by
    dsimp [p1, p2] at hp_eq
    split_ifs at hp_eq with ha hb hc
    · left; exact ⟨Fin.ext (congrArg Prod.fst hp_eq), Fin.ext (congrArg Prod.snd hp_eq)⟩
    · right; exact ⟨Fin.ext (congrArg Prod.fst hp_eq), Fin.ext (congrArg Prod.snd hp_eq)⟩
    · right; exact ⟨Fin.ext (congrArg Prod.snd hp_eq), Fin.ext (congrArg Prod.fst hp_eq)⟩
    · left; exact ⟨Fin.ext (congrArg Prod.snd hp_eq), Fin.ext (congrArg Prod.fst hp_eq)⟩
  rcases hpair with h | ⟨rfl, rfl⟩
  · exact h
  · exfalso
    have hiff := hdiff_eq.2
    omega

private lemma edgesList_root_adj {V : Type} (T : SimpleGraph V) (u : V)
    (rtOf : V → RTree) (vertsOf : V → List V) :
    ∀ (L : List V) (off : ℕ),
      (∀ c ∈ L, (vertsOf c).length = (rtOf c).size) →
      (∀ c ∈ L, (vertsOf c).Nodup) →
      (∀ c ∈ L, (vertsOf c)[0]? = some c) →
      (∀ c ∈ L, ∀ x ∈ vertsOf c, T.Adj u x → x = c) →
      ∀ (j : ℕ) (hj : j < (L.flatMap vertsOf).length),
        T.Adj u ((L.flatMap vertsOf)[j]'hj) →
        (0, off + j) ∈ RTree.edgesList 0 off (L.map rtOf) := by
  intro L
  induction L with
  | nil =>
    intro _ _ _ _ _ j hj _
    simp at hj
  | cons c rest ih =>
    intro off hlen hnd hhead huniq j hj hadj
    have hc_len : (vertsOf c).length = (rtOf c).size := hlen c (by simp)
    have hc_nd : (vertsOf c).Nodup := hnd c (by simp)
    have hc_0 : (vertsOf c)[0]? = some c := hhead c (by simp)
    simp only [List.flatMap_cons] at hj hadj
    simp only [List.map_cons, RTree.edgesList, List.mem_cons, List.mem_append]
    by_cases hlt : j < (vertsOf c).length
    · rw [List.getElem_append_left hlt] at hadj
      have hx_mem : (vertsOf c)[j]'hlt ∈ vertsOf c := List.getElem_mem hlt
      have hx_eq : (vertsOf c)[j]'hlt = c := huniq c (by simp) _ hx_mem hadj
      have h0_lt : 0 < (vertsOf c).length := by omega
      have hc_at0 : (vertsOf c)[0]'h0_lt = c := by
        have hget : (vertsOf c)[0]? = some ((vertsOf c)[0]'h0_lt) := List.getElem?_eq_getElem h0_lt
        rw [hget] at hc_0
        exact Option.some.inj hc_0
      have hj0 : j = 0 := by
        have hEq : (vertsOf c)[j]'hlt = (vertsOf c)[0]'h0_lt := hx_eq.trans hc_at0.symm
        exact (List.Nodup.getElem_inj_iff hc_nd).mp hEq
      subst hj0
      left; left; rfl
    · right
      have hge : (vertsOf c).length ≤ j := by omega
      rw [List.getElem_append_right hge] at hadj
      have hj' : j - (vertsOf c).length < (rest.flatMap vertsOf).length := by
        simp only [List.length_append] at hj; omega
      have hih := ih (off + (rtOf c).size)
        (fun x hx => hlen x (by simp [hx]))
        (fun x hx => hnd x (by simp [hx]))
        (fun x hx => hhead x (by simp [hx]))
        (fun x hx => huniq x (by simp [hx]))
        (j - (vertsOf c).length) hj' hadj
      rwa [show off + (rtOf c).size + (j - (vertsOf c).length) = off + j by omega] at hih

private lemma edgesList_inner_adj {V : Type} (T : SimpleGraph V)
    (rtOf : V → RTree) (vertsOf : V → List V) :
    ∀ (L : List V) (off : ℕ),
      L.Nodup →
      (∀ c ∈ L, (vertsOf c).length = (rtOf c).size) →
      (∀ c ∈ L, ∀ (i j : ℕ) (hi : i < (vertsOf c).length) (hj : j < (vertsOf c).length),
        T.Adj ((vertsOf c)[i]'hi) ((vertsOf c)[j]'hj) →
        (i, j) ∈ RTree.edges 0 (rtOf c) ∨ (j, i) ∈ RTree.edges 0 (rtOf c)) →
      (∀ c₁ ∈ L, ∀ c₂ ∈ L, c₁ ≠ c₂ → ∀ x ∈ vertsOf c₁, ∀ y ∈ vertsOf c₂, ¬ T.Adj x y) →
      ∀ (i j : ℕ) (hi : i < (L.flatMap vertsOf).length) (hj : j < (L.flatMap vertsOf).length),
        T.Adj ((L.flatMap vertsOf)[i]'hi) ((L.flatMap vertsOf)[j]'hj) →
        (off + i, off + j) ∈ RTree.edgesList 0 off (L.map rtOf) ∨
        (off + j, off + i) ∈ RTree.edgesList 0 off (L.map rtOf) := by
  intro L
  induction L with
  | nil =>
    intro _ _ _ _ _ i _ hi _ _
    simp at hi
  | cons c rest ih =>
    intro off hLnd hlen hadj_c hno_cross i j hi hj hadj
    have hc_not_rest : c ∉ rest := (List.nodup_cons.mp hLnd).1
    have hrest_nd : rest.Nodup := (List.nodup_cons.mp hLnd).2
    have hc_len : (vertsOf c).length = (rtOf c).size := hlen c (by simp)
    simp only [List.flatMap_cons] at hi hj hadj
    simp only [List.map_cons, RTree.edgesList, List.mem_cons, List.mem_append]
    by_cases hilt : i < (vertsOf c).length
    · by_cases hjlt : j < (vertsOf c).length
      · rw [List.getElem_append_left hilt, List.getElem_append_left hjlt] at hadj
        rcases hadj_c c (by simp) i j hilt hjlt hadj with h1 | h2
        · left; left; right
          have hs := RTree.edges_shift (rtOf c) 0 off i j h1
          rwa [Nat.add_zero] at hs
        · right; left; right
          have hs := RTree.edges_shift (rtOf c) 0 off j i h2
          rwa [Nat.add_zero] at hs
      · exfalso
        have hjge : (vertsOf c).length ≤ j := by omega
        rw [List.getElem_append_left hilt, List.getElem_append_right hjge] at hadj
        have hx_in : (vertsOf c)[i]'hilt ∈ vertsOf c := List.getElem_mem hilt
        have hy_in : (rest.flatMap vertsOf)[j - (vertsOf c).length]'(by simp only [List.length_append] at hj; omega) ∈
            rest.flatMap vertsOf := List.getElem_mem _
        rcases List.mem_flatMap.mp hy_in with ⟨c₂, hc₂_rest, hy_c₂⟩
        have hne : c ≠ c₂ := fun h => hc_not_rest (h ▸ hc₂_rest)
        exact hno_cross c (by simp) c₂ (by simp [hc₂_rest]) hne _ hx_in _ hy_c₂ hadj
    · by_cases hjlt : j < (vertsOf c).length
      · exfalso
        have hige : (vertsOf c).length ≤ i := by omega
        rw [List.getElem_append_right hige, List.getElem_append_left hjlt] at hadj
        have hy_in : (vertsOf c)[j]'hjlt ∈ vertsOf c := List.getElem_mem hjlt
        have hx_in : (rest.flatMap vertsOf)[i - (vertsOf c).length]'(by simp only [List.length_append] at hi; omega) ∈
            rest.flatMap vertsOf := List.getElem_mem _
        rcases List.mem_flatMap.mp hx_in with ⟨c₁, hc₁_rest, hx_c₁⟩
        have hne : c ≠ c₁ := fun h => hc_not_rest (h ▸ hc₁_rest)
        exact hno_cross c (by simp) c₁ (by simp [hc₁_rest]) hne _ hy_in _ hx_c₁ hadj.symm
      · have hige : (vertsOf c).length ≤ i := by omega
        have hjge : (vertsOf c).length ≤ j := by omega
        rw [List.getElem_append_right hige, List.getElem_append_right hjge] at hadj
        have hi' : i - (vertsOf c).length < (rest.flatMap vertsOf).length := by
          simp only [List.length_append] at hi; omega
        have hj' : j - (vertsOf c).length < (rest.flatMap vertsOf).length := by
          simp only [List.length_append] at hj; omega
        rcases ih (off + (rtOf c).size) hrest_nd
          (fun x hx => hlen x (by simp [hx]))
          (fun x hx => hadj_c x (by simp [hx]))
          (fun x hx y hy => hno_cross x (by simp [hx]) y (by simp [hy]))
          (i - (vertsOf c).length) (j - (vertsOf c).length) hi' hj' hadj with h1 | h2
        · left; right
          rwa [show off + (rtOf c).size + (i - (vertsOf c).length) = off + i by omega,
               show off + (rtOf c).size + (j - (vertsOf c).length) = off + j by omega] at h1
        · right; right
          rwa [show off + (rtOf c).size + (i - (vertsOf c).length) = off + i by omega,
               show off + (rtOf c).size + (j - (vertsOf c).length) = off + j by omega] at h2

private lemma walk_lift_subset {V : Type} (T : SimpleGraph V) {A B : Finset V} :
    ∀ {a b : (B : Set V)} (w : (T.induce (B : Set V)).Walk a b),
      (∀ x ∈ w.support, x.1 ∈ A) →
      ∃ (ha : a.1 ∈ A) (hb : b.1 ∈ A),
        (T.induce (A : Set V)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
  intro a b w hsupp
  induction w with
  | nil =>
    exact ⟨hsupp _ (by simp), hsupp _ (by simp), SimpleGraph.Reachable.refl _⟩
  | @cons x y z hxy q ih =>
    have hx : x.1 ∈ A := hsupp x (by simp)
    obtain ⟨hy, hz, hr⟩ := ih (fun v hv => hsupp v (by simp [hv]))
    have hadj : (T.induce (A : Set V)).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := hxy
    exact ⟨hx, hz, (SimpleGraph.Adj.reachable hadj).trans hr⟩

private lemma decompose_subtree {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) :
    ∀ (k : ℕ) (S : Finset V) (u : V),
      S.card = k → u ∈ S → (T.induce (S : Set V)).IsTree →
      ∃ (cs : List RTree) (verts : List V),
        (RTree.node cs).Canon ∧
        cs.length = (T.neighborFinset u ∩ S).card ∧
        (RTree.node cs).size = S.card ∧
        verts.length = S.card ∧
        verts.Nodup ∧
        (∀ v, v ∈ verts ↔ v ∈ S) ∧
        verts[0]? = some u ∧
        (∀ (i j : ℕ) (hi : i < verts.length) (hj : j < verts.length),
          T.Adj (verts[i]'hi) (verts[j]'hj) →
          (i, j) ∈ RTree.edges 0 (.node cs) ∨ (j, i) ∈ RTree.edges 0 (.node cs)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S u hcard hu htree
    let N : Finset V := T.neighborFinset u ∩ S
    let S' : Finset V := S.erase u
    have hN_sub_S' : N ⊆ S' := by
      intro c hc
      have huc : T.Adj u c := (SimpleGraph.mem_neighborFinset T u c).mp (Finset.mem_inter.mp hc).1
      have hcS : c ∈ S := (Finset.mem_inter.mp hc).2
      exact Finset.mem_erase.mpr ⟨(T.ne_of_adj huc).symm, hcS⟩
    let comp : V → Finset V := fun c =>
      if hc : c ∈ S' then
        S'.filter (fun v => ∃ hv : v ∈ S', (T.induce (S' : Set V)).Reachable ⟨c, hc⟩ ⟨v, hv⟩)
      else ∅
    have hcomp_sub : ∀ c, comp c ⊆ S' := by
      intro c; dsimp only [comp]; split_ifs
      · exact Finset.filter_subset _ _
      · exact Finset.empty_subset _
    have hcomp_self : ∀ c ∈ N, c ∈ comp c := by
      intro c hc
      have hcS' : c ∈ S' := hN_sub_S' hc
      dsimp only [comp]; rw [dif_pos hcS']
      exact Finset.mem_filter.mpr ⟨hcS', hcS', SimpleGraph.Reachable.refl _⟩
    have hno_path_N : ∀ (c₁ : V) (hc₁ : c₁ ∈ N) (c₂ : V) (hc₂ : c₂ ∈ N), c₁ ≠ c₂ →
        ¬ (T.induce (S' : Set V)).Reachable ⟨c₁, hN_sub_S' hc₁⟩ ⟨c₂, hN_sub_S' hc₂⟩ := by
      intro c₁ hc₁ c₂ hc₂ hne hreach
      obtain ⟨q, hq_path⟩ := hreach.exists_isPath
      let emb : (T.induce (S' : Set V)) ↪g (T.induce (S : Set V)) :=
        ⟨⟨fun x => ⟨x.1, Finset.mem_of_mem_erase x.2⟩,
          fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩, Iff.rfl⟩
      let qS : (T.induce (S : Set V)).Walk ⟨c₁, (Finset.mem_inter.mp hc₁).2⟩ ⟨c₂, (Finset.mem_inter.mp hc₂).2⟩ :=
        q.map emb.toHom
      have hqS_path : qS.IsPath := hq_path.map emb.injective
      have hu_not_qS : (⟨u, hu⟩ : (S : Set V)) ∉ qS.support := by
        intro hmem
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
        rcases hmem with ⟨x, _, hx⟩
        have hxu : x.1 = u := congrArg Subtype.val hx
        exact (Finset.mem_erase.mp x.2).1 hxu
      have huc1 : (T.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨c₁, (Finset.mem_inter.mp hc₁).2⟩ :=
        (SimpleGraph.mem_neighborFinset T u c₁).mp (Finset.mem_inter.mp hc₁).1
      have huc2 : (T.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨c₂, (Finset.mem_inter.mp hc₂).2⟩ :=
        (SimpleGraph.mem_neighborFinset T u c₂).mp (Finset.mem_inter.mp hc₂).1
      let p1 : (T.induce (S : Set V)).Walk ⟨u, hu⟩ ⟨c₂, (Finset.mem_inter.mp hc₂).2⟩ :=
        SimpleGraph.Walk.cons huc2 SimpleGraph.Walk.nil
      let p2 : (T.induce (S : Set V)).Walk ⟨u, hu⟩ ⟨c₂, (Finset.mem_inter.mp hc₂).2⟩ :=
        SimpleGraph.Walk.cons huc1 qS
      have hp1 : p1.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        simp only [p1, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.nodup_cons, List.mem_singleton, List.nodup_nil, List.not_mem_nil,
          not_false_eq_true, and_true]
        exact (T.induce (S : Set V)).ne_of_adj huc2
      have hp2 : p2.IsPath := SimpleGraph.Walk.IsPath.cons hqS_path hu_not_qS
      have heq := (htree.existsUnique_path ⟨u, hu⟩ ⟨c₂, (Finset.mem_inter.mp hc₂).2⟩).unique hp1 hp2
      have hsupp := congrArg SimpleGraph.Walk.support heq
      simp only [p1, p2, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.cons.injEq] at hsupp
      have hq_nil : qS.support = [⟨c₂, (Finset.mem_inter.mp hc₂).2⟩] := hsupp.2.symm
      have hc1_mem : (⟨c₁, (Finset.mem_inter.mp hc₁).2⟩ : (S : Set V)) ∈ qS.support :=
        SimpleGraph.Walk.start_mem_support qS
      rw [hq_nil, List.mem_singleton] at hc1_mem
      exact hne (congrArg Subtype.val hc1_mem)
    have hcomp_disj : Set.PairwiseDisjoint (N : Set V) comp := by
      intro c₁ hc₁ c₂ hc₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv1 hv2
      have hc₁' : c₁ ∈ S' := hN_sub_S' hc₁
      have hc₂' : c₂ ∈ S' := hN_sub_S' hc₂
      dsimp only [comp] at hv1 hv2
      rw [dif_pos hc₁'] at hv1
      rw [dif_pos hc₂'] at hv2
      rcases (Finset.mem_filter.mp hv1).2 with ⟨hv', hr1⟩
      rcases (Finset.mem_filter.mp hv2).2 with ⟨_, hr2⟩
      exact hno_path_N c₁ hc₁ c₂ hc₂ hne (hr1.trans hr2.symm)
    have hS'_eq : S' = N.biUnion comp := by
      ext v
      constructor
      · intro hv
        have hvS : v ∈ S := Finset.mem_of_mem_erase hv
        have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
        obtain ⟨p, hp⟩ := htree.1.exists_isPath ⟨u, hu⟩ ⟨v, hvS⟩
        cases p with
        | nil => exact (hvu rfl).elim
        | @cons _ c _ huc q =>
          have hcN : c.1 ∈ N :=
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset T u c.1).mpr huc, c.2⟩
          have hu_not : (⟨u, hu⟩ : (S : Set V)) ∉ q.support :=
            (List.nodup_cons.mp hp.support_nodup).1
          have hq_in : ∀ x ∈ q.support, x.1 ∈ S' := by
            intro x hx
            refine Finset.mem_erase.mpr ⟨?_, x.2⟩
            intro hxu
            have hxeq : x = ⟨u, hu⟩ := Subtype.ext hxu
            exact hu_not (hxeq ▸ hx)
          obtain ⟨hc', hv', hr⟩ := walk_lift_subset T q hq_in
          refine Finset.mem_biUnion.mpr ⟨c.1, hcN, ?_⟩
          dsimp only [comp]; rw [dif_pos hc']
          exact Finset.mem_filter.mpr ⟨hv', hv', hr⟩
      · intro hv
        rcases Finset.mem_biUnion.mp hv with ⟨c, _, hvc⟩
        exact hcomp_sub c hvc
    have hno_cross : ∀ c₁ ∈ N, ∀ c₂ ∈ N, c₁ ≠ c₂ →
        ∀ x ∈ comp c₁, ∀ y ∈ comp c₂, ¬ T.Adj x y := by
      intro c₁ hc₁ c₂ hc₂ hne x hx y hy hxy
      have hc₁' : c₁ ∈ S' := hN_sub_S' hc₁
      have hc₂' : c₂ ∈ S' := hN_sub_S' hc₂
      dsimp only [comp] at hx hy
      rw [dif_pos hc₁'] at hx
      rw [dif_pos hc₂'] at hy
      rcases (Finset.mem_filter.mp hx).2 with ⟨hx', hrx⟩
      rcases (Finset.mem_filter.mp hy).2 with ⟨hy', hry⟩
      have hadj' : (T.induce (S' : Set V)).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ := hxy
      exact hno_path_N c₁ hc₁ c₂ hc₂ hne (hrx.trans ((SimpleGraph.Adj.reachable hadj').trans hry.symm))
    have huniq_u : ∀ c ∈ N, ∀ x ∈ comp c, T.Adj u x → x = c := by
      intro c hc x hx hux
      by_contra hne
      have hxN : x ∈ N :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset T u x).mpr hux,
          Finset.mem_of_mem_erase (hcomp_sub c hx)⟩
      have hx_self : x ∈ comp x := hcomp_self x hxN
      exact Finset.disjoint_left.mp (hcomp_disj hc hxN (Ne.symm hne)) hx hx_self
    have hcomp_tree : ∀ c ∈ N, (T.induce (comp c : Set V)).IsTree := by
      intro c hc
      have hc' : c ∈ S' := hN_sub_S' hc
      have _ : Nonempty (comp c : Set V) := ⟨⟨c, hcomp_self c hc⟩⟩
      refine ⟨SimpleGraph.Connected.mk (fun x y => ?_), ?_⟩
      · have hx : x.1 ∈ S'.filter (fun v => ∃ hv : v ∈ S', (T.induce (S' : Set V)).Reachable ⟨c, hc'⟩ ⟨v, hv⟩) := by
          have hx0 : x.1 ∈ comp c := x.2
          simpa [comp, hc'] using hx0
        have hy : y.1 ∈ S'.filter (fun v => ∃ hv : v ∈ S', (T.induce (S' : Set V)).Reachable ⟨c, hc'⟩ ⟨v, hv⟩) := by
          have hy0 : y.1 ∈ comp c := y.2
          simpa [comp, hc'] using hy0
        rcases (Finset.mem_filter.mp hx).2 with ⟨hx', hrx⟩
        rcases (Finset.mem_filter.mp hy).2 with ⟨hy', hry⟩
        obtain ⟨w⟩ := hrx.symm.trans hry
        have hw_in : ∀ z ∈ w.support, z.1 ∈ comp c := by
          intro z hz
          dsimp only [comp]; rw [dif_pos hc']
          refine Finset.mem_filter.mpr ⟨z.2, z.2, ?_⟩
          exact hrx.trans (SimpleGraph.Walk.reachable (w.takeUntil z hz))
        obtain ⟨_, _, hr⟩ := walk_lift_subset T w hw_in
        exact hr
      · intro x w hw
        let emb : (T.induce (comp c : Set V)) ↪g (T.induce (S : Set V)) :=
          ⟨⟨fun z => ⟨z.1, Finset.mem_of_mem_erase (hcomp_sub c z.2)⟩,
            fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩, Iff.rfl⟩
        exact htree.2 (w.map emb.toHom) (hw.map emb.injective)
    have hcomp_lt : ∀ c ∈ N, (comp c).card < k := by
      intro c hc
      have hle : (comp c).card ≤ S'.card := Finset.card_le_card (hcomp_sub c)
      have hlt : S'.card < S.card := Finset.card_erase_lt_of_mem hu
      omega
    have hsub_ex : ∀ c : V, ∃ (rt : RTree) (vs : List V),
        c ∈ N →
          rt.Canon ∧ rt.size = (comp c).card ∧ vs.length = (comp c).card ∧
          vs.Nodup ∧ (∀ v, v ∈ vs ↔ v ∈ comp c) ∧ vs[0]? = some c ∧
          (∀ (i j : ℕ) (hi : i < vs.length) (hj : j < vs.length),
            T.Adj (vs[i]'hi) (vs[j]'hj) →
            (i, j) ∈ RTree.edges 0 rt ∨ (j, i) ∈ RTree.edges 0 rt) := by
      intro c
      by_cases hc : c ∈ N
      · obtain ⟨cs_c, vs_c, h1, _, h3, h4, h5, h6, h7, h8⟩ :=
          ih (comp c).card (hcomp_lt c hc) (comp c) c rfl (hcomp_self c hc) (hcomp_tree c hc)
        exact ⟨.node cs_c, vs_c, fun _ => ⟨h1, h3, h4, h5, h6, h7, h8⟩⟩
      · exact ⟨.node [], [], fun h => (hc h).elim⟩
    choose rtOf vertsOf hsub using hsub_ex
    let leChild : V → V → Bool := fun x y => RTree.le (rtOf x) (rtOf y)
    let L_N : List V := N.toList.mergeSort leChild
    have hLN_perm : L_N.Perm N.toList := List.mergeSort_perm N.toList leChild
    have hLN_nodup : L_N.Nodup := hLN_perm.nodup_iff.mpr (Finset.nodup_toList N)
    have hLN_mem : ∀ c, c ∈ L_N ↔ c ∈ N := fun c => by rw [hLN_perm.mem_iff, Finset.mem_toList]
    have hLN_len : L_N.length = N.card := by
      rw [hLN_perm.length_eq, Finset.length_toList]
    have hLN_pw : L_N.Pairwise (fun x y => RTree.le (rtOf x) (rtOf y) = true) := by
      have hpw := List.pairwise_mergeSort (le := leChild)
        (fun x y z hxy hyz => RTree.le_trans hxy hyz)
        (fun x y => by simp only [leChild, Bool.or_eq_true]; exact RTree.le_total _ _)
        N.toList
      exact hpw
    let cs : List RTree := L_N.map rtOf
    let verts : List V := u :: L_N.flatMap vertsOf
    have hlistSize_eq : ∀ L : List V, RTree.listSize (L.map rtOf) = (L.map (fun c => (rtOf c).size)).sum := by
      intro L
      induction L with
      | nil => simp [RTree.listSize]
      | cons x xs ihL => simp [RTree.listSize, ihL]
    have hsum_comp : (L_N.map (fun c => (rtOf c).size)).sum = S'.card := by
      have hmap_eq : L_N.map (fun c => (rtOf c).size) = L_N.map (fun c => (comp c).card) := by
        apply List.map_congr_left
        intro c hc
        exact (hsub c ((hLN_mem c).mp hc)).2.1
      have hsum_N : (N.toList.map (fun c => (comp c).card)).sum = N.sum (fun c => (comp c).card) := by
        rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
      rw [hmap_eq, (hLN_perm.map (fun c => (comp c).card)).sum_eq, hsum_N,
        ← Finset.card_biUnion hcomp_disj, ← hS'_eq]
    have hS'_card : S'.card + 1 = S.card := Finset.card_erase_add_one hu
    refine ⟨cs, verts, ?_, ?_, ?_, ?_, ?_, ?_, by simp [verts], ?_⟩
    · refine ⟨List.pairwise_map.mpr hLN_pw, RTree.listCanon_of_forall ?_⟩
      intro t ht
      rcases List.mem_map.mp ht with ⟨c, hc, rfl⟩
      exact (hsub c ((hLN_mem c).mp hc)).1
    · simp only [cs, List.length_map, hLN_len]; rfl
    · simp only [RTree.size, cs, hlistSize_eq, hsum_comp]
      omega
    · simp only [verts, List.length_cons, List.length_flatMap]
      have hmap_len : L_N.map (fun c => (vertsOf c).length) = L_N.map (fun c => (rtOf c).size) := by
        apply List.map_congr_left
        intro c hc
        have h := hsub c ((hLN_mem c).mp hc)
        omega
      rw [hmap_len, hsum_comp]
      omega
    · rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hu_in
        rcases List.mem_flatMap.mp hu_in with ⟨c, hc, huc⟩
        have hcN : c ∈ N := (hLN_mem c).mp hc
        have huS' : u ∈ S' := hcomp_sub c ((hsub c hcN).2.2.2.2.1 u |>.mp huc)
        exact (Finset.mem_erase.mp huS').1 rfl
      · rw [List.nodup_flatMap]
        refine ⟨fun c hc => (hsub c ((hLN_mem c).mp hc)).2.2.2.1, ?_⟩
        refine hLN_nodup.imp_of_mem (fun {c₁ c₂} hc₁ hc₂ hne => ?_)
        dsimp only [Function.onFun]
        rw [List.disjoint_iff_ne]
        intro x hx y hy hxy
        subst hxy
        have h1 : x ∈ comp c₁ := ((hsub c₁ ((hLN_mem c₁).mp hc₁)).2.2.2.2.1 x).mp hx
        have h2 : x ∈ comp c₂ := ((hsub c₂ ((hLN_mem c₂).mp hc₂)).2.2.2.2.1 x).mp hy
        exact Finset.disjoint_left.mp (hcomp_disj ((hLN_mem c₁).mp hc₁) ((hLN_mem c₂).mp hc₂) hne) h1 h2
    · intro v
      simp only [verts, List.mem_cons, List.mem_flatMap]
      constructor
      · rintro (rfl | ⟨c, hc, hvc⟩)
        · exact hu
        · exact Finset.mem_of_mem_erase (hcomp_sub c (((hsub c ((hLN_mem c).mp hc)).2.2.2.2.1 v).mp hvc))
      · intro hvS
        by_cases hvu : v = u
        · left; exact hvu
        · right
          have hvS' : v ∈ S' := Finset.mem_erase.mpr ⟨hvu, hvS⟩
          rw [hS'_eq] at hvS'
          rcases Finset.mem_biUnion.mp hvS' with ⟨c, hcN, hvc⟩
          exact ⟨c, (hLN_mem c).mpr hcN, ((hsub c hcN).2.2.2.2.1 v).mpr hvc⟩
    · intro i j hi hj hadj
      simp only [RTree.edges, cs]
      have hlen_c : ∀ c ∈ L_N, (vertsOf c).length = (rtOf c).size := fun c hc => by
        have h := hsub c ((hLN_mem c).mp hc); omega
      have hnd_c : ∀ c ∈ L_N, (vertsOf c).Nodup := fun c hc => (hsub c ((hLN_mem c).mp hc)).2.2.2.1
      have hhead_c : ∀ c ∈ L_N, (vertsOf c)[0]? = some c := fun c hc => (hsub c ((hLN_mem c).mp hc)).2.2.2.2.2.1
      have huniq_c : ∀ c ∈ L_N, ∀ x ∈ vertsOf c, T.Adj u x → x = c := fun c hc x hx =>
        huniq_u c ((hLN_mem c).mp hc) x (((hsub c ((hLN_mem c).mp hc)).2.2.2.2.1 x).mp hx)
      have hadj_c : ∀ c ∈ L_N, ∀ (a b : ℕ) (ha : a < (vertsOf c).length) (hb : b < (vertsOf c).length),
          T.Adj ((vertsOf c)[a]'ha) ((vertsOf c)[b]'hb) →
          (a, b) ∈ RTree.edges 0 (rtOf c) ∨ (b, a) ∈ RTree.edges 0 (rtOf c) :=
        fun c hc => (hsub c ((hLN_mem c).mp hc)).2.2.2.2.2.2
      have hnc_c : ∀ c₁ ∈ L_N, ∀ c₂ ∈ L_N, c₁ ≠ c₂ → ∀ x ∈ vertsOf c₁, ∀ y ∈ vertsOf c₂, ¬ T.Adj x y :=
        fun c₁ hc₁ c₂ hc₂ hne x hx y hy =>
          hno_cross c₁ ((hLN_mem c₁).mp hc₁) c₂ ((hLN_mem c₂).mp hc₂) hne
            x (((hsub c₁ ((hLN_mem c₁).mp hc₁)).2.2.2.2.1 x).mp hx)
            y (((hsub c₂ ((hLN_mem c₂).mp hc₂)).2.2.2.2.1 y).mp hy)
      cases i with
      | zero =>
        cases j with
        | zero => exact (T.loopless.irrefl u hadj).elim
        | succ j' =>
          left
          have hj' : j' < (L_N.flatMap vertsOf).length := by simp only [verts, List.length_cons] at hj; omega
          have h := edgesList_root_adj T u rtOf vertsOf L_N 1 hlen_c hnd_c hhead_c huniq_c j' hj' hadj
          rwa [show 1 + j' = j' + 1 by omega] at h
      | succ i' =>
        cases j with
        | zero =>
          right
          have hi' : i' < (L_N.flatMap vertsOf).length := by simp only [verts, List.length_cons] at hi; omega
          have h := edgesList_root_adj T u rtOf vertsOf L_N 1 hlen_c hnd_c hhead_c huniq_c i' hi' hadj.symm
          rwa [show 1 + i' = i' + 1 by omega] at h
        | succ j' =>
          have hi' : i' < (L_N.flatMap vertsOf).length := by simp only [verts, List.length_cons] at hi; omega
          have hj' : j' < (L_N.flatMap vertsOf).length := by simp only [verts, List.length_cons] at hj; omega
          rcases edgesList_inner_adj T rtOf vertsOf L_N 1 hLN_nodup hlen_c hadj_c hnc_c i' j' hi' hj' hadj with h1 | h2
          · left; rwa [show 1 + i' = i' + 1 by omega, show 1 + j' = j' + 1 by omega] at h1
          · right; rwa [show 1 + i' = i' + 1 by omega, show 1 + j' = j' + 1 by omega] at h2

end KotzigSmallDeg4


private theorem kotzig_deg4 {V : Type} [Finite V]
    (T : SimpleGraph V) (hcard : Nat.card V ≤ 10) (htree : T.IsTree)
    (n : ℕ) (hn : T.edgeSet.ncard = n) (hdeg4 : ∃ r : V, 3 < (T.neighborSet r).ncard) :
    ∃ e : V ↪ Fin (2 * n + 1), Function.Injective (fun d : T.Dart => e d.snd - e d.fst) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hcardV_le : Fintype.card V ≤ 10 := by simpa [Nat.card_eq_fintype_card] using hcard
  have hedge_card : T.edgeFinset.card = n := by
    rw [← hn, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  have hcardV : Fintype.card V = n + 1 := by
    have ht := htree.card_edgeFinset
    omega
  obtain ⟨r, hr_deg⟩ := hdeg4
  rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset,
    SimpleGraph.card_neighborFinset_eq_degree] at hr_deg
  have hge5 : 5 ≤ Fintype.card V := by
    have h1 : (insert r (T.neighborFinset r)).card = T.degree r + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]),
        SimpleGraph.card_neighborFinset_eq_degree]
    have h2 : (insert r (T.neighborFinset r)).card ≤ Fintype.card V :=
      (Finset.card_le_univ _).trans (by simp)
    omega
  have htree_univ : (T.induce ((Finset.univ : Finset V) : Set V)).IsTree := by
    have _ : Nonempty ((Finset.univ : Finset V) : Set V) := ⟨⟨r, Finset.mem_univ r⟩⟩
    let e : (T.induce ((Finset.univ : Finset V) : Set V)) ≃g T :=
      ⟨⟨fun x => x.1, fun x => ⟨x, Finset.mem_univ x⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
    refine ⟨SimpleGraph.Connected.mk (fun x y => ?_), fun x w hw => ?_⟩
    · obtain ⟨w⟩ := htree.1 x.1 y.1
      exact ⟨w.map e.symm.toHom⟩
    · exact htree.2 (w.map e.toHom) (hw.map e.injective)
  obtain ⟨cs, verts, hcan, hcs_deg, hrt_sz, hv_len, hv_nd, hv_mem, _, hv_adj⟩ :=
    KotzigSmallDeg4.decompose_subtree T (Fintype.card V) Finset.univ r (Finset.card_univ) (Finset.mem_univ r) htree_univ
  rw [Finset.card_univ] at hrt_sz hv_len
  rw [Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree] at hcs_deg
  have hchk : KotzigSmallDeg4.checkGraceful (.node cs) = true :=
    KotzigSmallDeg4.checkGraceful_of_deg4 hcan (by omega) (by omega) (by omega)
  obtain ⟨e0, he0⟩ := KotzigSmallDeg4.labeling_of_checkGraceful (.node cs) n (by omega) hchk
  let ψ_to : Fin (n + 1) → V := fun i => verts[i.val]'(by omega)
  have hψ_inj : Function.Injective ψ_to := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hv_nd).mp hij)
  have hψ_bij : Function.Bijective ψ_to :=
    (Fintype.bijective_iff_injective_and_card ψ_to).mpr ⟨hψ_inj, by rw [Fintype.card_fin, hcardV]⟩
  let ψ : Fin (n + 1) ≃ V := Equiv.ofBijective ψ_to hψ_bij
  let e : V ↪ Fin (2 * n + 1) := ψ.symm.toEmbedding.trans e0
  refine ⟨e, fun d₁ d₂ hdiff => ?_⟩
  have h1 : ((ψ.symm d₁.fst).val, (ψ.symm d₁.snd).val) ∈ KotzigSmallDeg4.RTree.edges 0 (.node cs) ∨
      ((ψ.symm d₁.snd).val, (ψ.symm d₁.fst).val) ∈ KotzigSmallDeg4.RTree.edges 0 (.node cs) := by
    apply hv_adj (ψ.symm d₁.fst).val (ψ.symm d₁.snd).val (by omega) (by omega)
    change T.Adj (ψ (ψ.symm d₁.fst)) (ψ (ψ.symm d₁.snd))
    simp only [Equiv.apply_symm_apply]
    exact d₁.adj
  have h2 : ((ψ.symm d₂.fst).val, (ψ.symm d₂.snd).val) ∈ KotzigSmallDeg4.RTree.edges 0 (.node cs) ∨
      ((ψ.symm d₂.snd).val, (ψ.symm d₂.fst).val) ∈ KotzigSmallDeg4.RTree.edges 0 (.node cs) := by
    apply hv_adj (ψ.symm d₂.fst).val (ψ.symm d₂.snd).val (by omega) (by omega)
    change T.Adj (ψ (ψ.symm d₂.fst)) (ψ (ψ.symm d₂.snd))
    simp only [Equiv.apply_symm_apply]
    exact d₂.adj
  obtain ⟨hfst, hsnd⟩ := he0 _ _ _ _ h1 h2 hdiff
  ext
  · exact ψ.symm.injective hfst
  · exact ψ.symm.injective hsnd


private theorem kotzig_le_ten {V : Type} [Finite V] (T : SimpleGraph V)
    (hcard : Nat.card V ≤ 10) (htree : T.IsTree) (n : ℕ) (hn : T.edgeSet.ncard = n) :
    ∃ e : V ↪ Fin (2 * n + 1), Function.Injective (fun d : T.Dart => e d.snd - e d.fst) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hn0 : n = 0
  · subst hn0
    have hedge_card : T.edgeFinset.card = 0 := by
      rw [← hn, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    have hcardV : Fintype.card V = 1 := by
      have ht := htree.card_edgeFinset
      omega
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine ⟨⟨fun _ => ⟨0, by omega⟩, fun a b _ => Subsingleton.elim a b⟩, fun d₁ _ _ => ?_⟩
    exact (T.ne_of_adj d₁.adj (Subsingleton.elim d₁.fst d₁.snd)).elim
  · by_cases hdeg4 : ∃ r : V, 3 < (T.neighborSet r).ncard
    · exact kotzig_deg4 T hcard htree n hn hdeg4
    · exact kotzig_subcubic_pos T hcard htree n hn (by omega)
        (fun v => not_lt.mp (fun hv => hdeg4 ⟨v, hv⟩))

theorem OMA.solution : OMA.R_KotzigConjecture_kotzig_conjecture_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro V hfin T hcard htree n hn _ _ _ _
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨e, he_inj⟩ := kotzig_le_ten T hcard htree n hn
  have hedge_card : T.edgeFinset.card = n := by
    rw [← hn, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  let dartEquiv : T.Dart ≃ Σ v : V, T.neighborSet v :=
    { toFun := fun d => ⟨d.fst, d.snd, d.adj⟩
      invFun := fun p => ⟨(p.1, p.2.1), p.2.2⟩
      left_inv := fun d => by cases d with | mk toProd adj => cases toProd; rfl
      right_inv := fun p => by rcases p with ⟨v, ⟨w, h⟩⟩; rfl }
  have hcard_dart : Fintype.card T.Dart = 2 * n := by
    rw [Fintype.card_congr dartEquiv, Fintype.card_sigma]
    simp only [SimpleGraph.card_neighborSet_eq_degree]
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges, hedge_card]
  let f : T.Dart → {x : Fin (2 * n + 1) // x ≠ 0} := fun d =>
    ⟨e d.snd - e d.fst, sub_ne_zero.mpr (fun h => T.ne_of_adj d.adj (e.injective h).symm)⟩
  have hf_inj : Function.Injective f := fun d₁ d₂ h => he_inj (congrArg Subtype.val h)
  have hcard_nz : Fintype.card {x : Fin (2 * n + 1) // x ≠ 0} = 2 * n := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    omega
  have hf_surj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [hcard_dart, hcard_nz]⟩).2
  refine ⟨e, fun d hd => ?_⟩
  obtain ⟨dart, hdart⟩ := hf_surj ⟨d, hd⟩
  exact ⟨dart.fst, dart.snd, dart.adj, congrArg Subtype.val hdart⟩
