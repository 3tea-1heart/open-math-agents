import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/229770
-- Credit: @ivillar, @theopavlove, @faddat
-- Source: https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7774
-- Source: https://lefttosolve.com/r/102766

/- Step GracefulLabeling.graceful_tree_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction GracefulLabeling.graceful_tree_conjecture.R1.H2.R1.
Credit: @ivillar (original proof). A fold set must contain t (its label q would otherwise stay q)
and is closed under both propagation rules (edge lengths and injectivity), so it contains the
component of t, where the reflected label q + h - f x < q forces h < f x. Conversely the
component of t itself is a valid fold set. -/

open SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R1.H1 := by
  classical
  intro V T f q h t hinj hle ht hhq
  let R : V → V → Prop := fun a b =>
    (T.Adj a b ∧ 2 * f a ≠ q + h ∧ 2 * f b ≠ q + h) ∨ f a + f b = q + h
  constructor
  · rintro ⟨s, hginj, hglt, hgd⟩
    intro x hx
    have inside : x ∈ s := by
      induction hx with
      | refl =>
        by_contra hn
        simpa [hn, ht] using hglt t
      | @tail a b _ step ha =>
        by_contra hb
        have hla := hle a
        have hlb := hle b
        rcases step with ⟨adj, h₁, h₂⟩ | sum
        · have := hgd a b adj
          simp only [if_pos ha, if_neg hb, Nat.dist] at this
          omega
        · have eq := @hginj a b (by simp only [if_pos ha, if_neg hb]; omega)
          exact hb (eq ▸ ha)
    have := hglt x
    simp only [if_pos inside] at this
    omega
  · intro hreach
    let C : Set V := {x | Relation.ReflTransGen R t x}
    -- One symmetric closure rule handles both constraints.
    have sync (a b : V) (r : R a b) : a ∈ C ↔ b ∈ C := by
      refine ⟨fun ha => Relation.ReflTransGen.tail ha r,
        fun hb => Relation.ReflTransGen.tail hb ?_⟩
      rcases r with ⟨adj, ha, hb'⟩ | eq
      · exact Or.inl ⟨adj.symm, hb', ha⟩
      · exact Or.inr ((Nat.add_comm _ _).trans eq)
    refine ⟨C, ?_, ?_, ?_⟩
    · intro x y hxy
      dsimp only at hxy
      apply hinj
      have hx := hle x
      have hy := hle y
      by_cases eq : f x + f y = q + h
      · rw [if_congr (sync x y (Or.inr eq)) rfl rfl] at hxy
        split_ifs at hxy <;> omega
      · split_ifs at hxy <;> omega
    · intro x
      have hle' := hle x
      by_cases hx : x ∈ C
      · simp only [if_pos hx]
        have := hreach x hx
        omega
      · simp only [if_neg hx]
        refine lt_of_le_of_ne hle' fun eq => hx ?_
        rw [hinj (eq.trans ht.symm)]
        exact Relation.ReflTransGen.refl
    · intro a b adj
      have ha := hle a
      have hb := hle b
      simp only [Nat.dist]
      by_cases mid : 2 * f a = q + h ∨ 2 * f b = q + h
      · split_ifs <;> omega
      · obtain ⟨h₁, h₂⟩ := not_or.mp mid
        rw [if_congr (sync a b (Or.inl ⟨adj, h₁, h₂⟩)) rfl rfl]
        split_ifs <;> omega
