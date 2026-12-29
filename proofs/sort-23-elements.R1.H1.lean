import OMAReductions.R_sort_23_elements_R1
import Mathlib

-- Credit: Florian Stober and Armin Weiß
-- Source: https://arxiv.org/abs/2206.05597
-- Source: https://lefttosolve.com/cs/p/sort-23-elements

namespace Sort23Proof
open OMA.S_sort_23_elements
open OMA.R_sort_23_elements_R1

def relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) : OMA.S_sort_23_elements.Tree n → OMA.S_sort_23_elements.Tree n
  | .leaf p => .leaf (p.trans σ)
  | .cmp i j l r => .cmp (σ i) (σ j) (relabel σ l) (relabel σ r)

theorem relabel_depth {n} (σ : Equiv.Perm (Fin n)) (t : OMA.S_sort_23_elements.Tree n) :
    (relabel σ t).depth = t.depth := by
  induction t with
  | leaf p => rfl
  | cmp i j l r hl hr => simp [relabel, Tree.depth, hl, hr]

theorem relabel_run {n} (σ : Equiv.Perm (Fin n)) (t : OMA.S_sort_23_elements.Tree n)
    (rank : Equiv.Perm (Fin n)) :
    (relabel σ t).run rank = (t.run (σ.trans rank)).trans σ := by
  induction t with
  | leaf p => rfl
  | cmp i j l r hl hr =>
    by_cases h : rank (σ i) < rank (σ j)
    · simpa [relabel, Tree.run, h] using hl
    · simpa [relabel, Tree.run, h] using hr

noncomputable def outputs {n : ℕ} : OMA.S_sort_23_elements.Tree n → Finset (Equiv.Perm (Fin n))
  | .leaf p => {p}
  | .cmp _ _ l r => outputs l ∪ outputs r

theorem outputs_bound {n} (t : OMA.S_sort_23_elements.Tree n) : (outputs t).card ≤ 2 ^ t.depth := by
  classical
  induction t with
  | leaf p => simp [outputs, Tree.depth]
  | cmp i j l r hl hr =>
    change (outputs l ∪ outputs r).card ≤ 2 ^ (max l.depth r.depth + 1)
    calc
      _ ≤ (outputs l).card + (outputs r).card := Finset.card_union_le _ _
      _ ≤ 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth := by
        exact Nat.add_le_add (hl.trans (Nat.pow_le_pow_right (by decide) (le_max_left ..)))
          (hr.trans (Nat.pow_le_pow_right (by decide) (le_max_right ..)))
      _ = _ := by rw [pow_succ]; omega

theorem run_mem {n} (t : OMA.S_sort_23_elements.Tree n) (rank : Equiv.Perm (Fin n)) :
    t.run rank ∈ outputs t := by
  classical
  induction t with
  | leaf p => simp [Tree.run, outputs]
  | cmp i j l r hl hr =>
    by_cases h : rank i < rank j
    · simp [Tree.run, outputs, h, hl]
    · simp [Tree.run, outputs, h, hr]

theorem result : H1 := by
  classical
  constructor
  · intro n d hn ht
    obtain ⟨t, hd, hs⟩ := ht
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    let σ : Equiv.Perm (Fin n) := Equiv.swap i j
    refine ⟨.cmp i j t (relabel σ t), ?_, ?_⟩
    · simp [Tree.depth, relabel_depth]
      omega
    · intro rank
      by_cases h : rank i < rank j
      · simpa [Tree.run, h] using hs rank h
      · have hij : i ≠ j := by intro he; have : (0 : ℕ) = 1 := congrArg Fin.val he; omega
        have hj : rank j < rank i := lt_of_le_of_ne (le_of_not_gt h)
          (fun he => hij (rank.injective he.symm))
        have hswap : (σ.trans rank) i < (σ.trans rank) j := by
          simpa [σ, Equiv.swap_apply_left, Equiv.swap_apply_right] using hj
        have he := hs (σ.trans rank) hswap
        have he' : (relabel σ t).run rank = rank.symm := by
          rw [relabel_run, he]
          ext k
          simp [σ]
        simpa [Tree.run, h] using he'
  · intro n t ht
    have hall : (Finset.univ : Finset (Equiv.Perm (Fin n))) ⊆ outputs t := by
      intro p _
      simpa [Tree.Sorts] using (show p ∈ outputs t from by
        have h := run_mem t p.symm
        rw [ht p.symm] at h
        simpa using h)
    have hc := (Finset.card_le_card hall).trans (outputs_bound t)
    simpa [Fintype.card_perm] using hc

end Sort23Proof

theorem OMA.solution : OMA.R_sort_23_elements_R1.H1 := Sort23Proof.result
