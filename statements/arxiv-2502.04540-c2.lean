-- corrects: arxiv-2502.04540
import Mathlib

/-!
# Intermediate cop numbers of finitely generated groups (Question K)

**Correction (second reading).** The previous version stated Conjecture 6.3 of the paper, on
finitely *presented* groups. The question is Question K, on finitely *generated* groups, on which
the authors say they have no opinion. This version replaces `Group.IsFinitelyPresented G` by
`Group.FG G`. Nothing else in the statement or the definitions is changed.

Source: Raphael Appenzeller and Kevin Klinge, *Cops and robbers for hyperbolic and virtually free
groups*, https://arxiv.org/abs/2502.04540v2, Question K (first asked by Lee, Martínez-Pedroza and
Rodríguez-Quinche): are there any finitely generated groups with weak and/or strong cop numbers not
equal to `1` or `∞`?

Notes.
* `main` is the answer "no": both numbers are always `1` or `∞`. Its negation is the existence of a
  finitely generated group with a finite cop number other than `1`.
* `S` is a finite generating set, so `Group.FG G` follows from the second hypothesis; it is kept
  for readability. The cop numbers do not depend on `S`.
* Version 2 of the paper records that the weak half is now a theorem: F. Lehner, *On weak cop
  numbers of transitive graphs*, Discrete Math. 348 (2025), 114559. What remains open is the
  strong half. The statement keeps both, as the question does.
-/

namespace OMA.S_arxiv_2502_04540_c2

universe u

def cayleyGraph {G : Type u} [Group G] (S : Finset G) : SimpleGraph G where
  Adj x y := x ≠ y ∧ (x⁻¹ * y ∈ S ∨ y⁻¹ * x ∈ S)
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    intro x h
    exact h.1 rfl

structure Move {V : Type u} (Γ : SimpleGraph V) where
  departure : V
  arrival : V
  walk : Γ.Walk departure arrival

def position {V : Type u} {Γ : SimpleGraph V} (start : V) (moves : ℕ → Move Γ) :
    ℕ → V
  | 0 => start
  | t + 1 => (moves t).arrival

def LegalMoves {V : Type u} {Γ : SimpleGraph V} (speed : ℕ) (start : V)
    (moves : ℕ → Move Γ) : Prop :=
  ∀ t, (moves t).departure = position start moves t ∧ (moves t).walk.length ≤ speed

structure CopStrategy {V : Type u} (Γ : SimpleGraph V) (k : ℕ) where
  initial : Fin k → V
  move : V → List (Move Γ) → Fin k → Move Γ

def Captured {V : Type u} {Γ : SimpleGraph V} {k : ℕ} (reach : ℕ) (start : V)
    (robber : ℕ → Move Γ) (cops : Fin k → ℕ → Move Γ) : Prop :=
  ∃ (t : ℕ) (i : Fin k),
    (∃ x ∈ (cops i t).walk.support, Γ.dist x (position start robber t) ≤ reach) ∨
      ∃ x ∈ (robber t).walk.support, Γ.dist (cops i t).arrival x ≤ reach

def EventuallyDefends {V : Type u} {Γ : SimpleGraph V} (base : V) (R : ℕ)
    (robber : ℕ → Move Γ) : Prop :=
  ∃ T : ℕ, ∀ t ≥ T, ∀ x ∈ (robber t).walk.support, R < Γ.dist base x

def HasWinningStrategy {V : Type u} (Γ : SimpleGraph V) (k : ℕ) (base : V)
    (copSpeed robberSpeed reach R : ℕ) : Prop :=
  ∃ s : CopStrategy Γ k, ∀ start : V, ∀ robber : ℕ → Move Γ,
    LegalMoves robberSpeed start robber →
    let cops := fun (i : Fin k) (t : ℕ) => s.move start ((List.range t).map robber) i
    (∀ i, LegalMoves copSpeed (s.initial i) (cops i)) ∧
      (Captured reach start robber cops ∨ EventuallyDefends base R robber)

def WeakWin {V : Type u} (Γ : SimpleGraph V) (k : ℕ) : Prop :=
  0 < k ∧ ∀ base : V, ∃ copSpeed reach : ℕ, 0 < copSpeed ∧ 0 < reach ∧
    ∀ robberSpeed R : ℕ, 0 < robberSpeed → 0 < R →
      HasWinningStrategy Γ k base copSpeed robberSpeed reach R

def StrongWin {V : Type u} (Γ : SimpleGraph V) (k : ℕ) : Prop :=
  0 < k ∧ ∀ base : V, ∃ copSpeed : ℕ, 0 < copSpeed ∧
    ∀ robberSpeed : ℕ, 0 < robberSpeed → ∃ reach : ℕ, 0 < reach ∧
      ∀ R : ℕ, 0 < R → HasWinningStrategy Γ k base copSpeed robberSpeed reach R

/-- Question K, negative form: the cop-number dichotomies for finitely generated groups. -/
theorem main :
    ∀ (G : Type u) [Group G] [Group.FG G] (S : Finset G),
      Subgroup.closure (S : Set G) = ⊤ →
      (WeakWin (cayleyGraph S) 1 ∨ ¬ ∃ k, WeakWin (cayleyGraph S) k) ∧
        (StrongWin (cayleyGraph S) 1 ∨ ¬ ∃ k, StrongWin (cayleyGraph S) k) := by
  sorry

end OMA.S_arxiv_2502_04540_c2
