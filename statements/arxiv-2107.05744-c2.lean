-- corrects: arxiv-2107.05744
import Mathlib

/-!
# Dense Sidon sets in abelian groups come from projective planes

Source: https://arxiv.org/abs/2107.05744, Conjecture 5.1 (Eberhard and Manners):
"Suppose S is a dense Sidon set in an abelian group G of order n. Then G acts faithfully on a
projective plane P of size |P| = (1 + o(1))n in such a way that for some point p and line ℓ,
S ⊂ {g ∈ G : pg ∈ ℓ}."
Credit: corrects the first edition of this statement (no author named in it).

What was wrong with the former edition. It stated Conjecture 5.3, which the source calls a "basic
case": G = F_p^2 and S of size exactly p. A proof of it would not answer the question.

The reading chosen.
* "Dense" is the source's definition, |S| ≥ (1 - o(1)) n^(1/2). The two o(1) are written out: for
  every `ε > 0` there are `δ > 0` and `N` such that every Sidon set with `|S| ≥ (1 - δ) √n` in an
  abelian group of order `n ≥ N` comes from a plane with `| |P| - n | ≤ ε n`.
* The stabilizers of `p` and `ℓ` are trivial. This is part of the construction of the source
  (Section 1 and Corollary 2.4), and it is what makes the conjecture equivalent, as the source
  says after it, to completing the development of `S` by `o(n)` points and lines. Without it the
  conclusion is empty for some groups: the translations of an affine plane fix every point at
  infinity and the line at infinity, and for these the set {g : pg ∈ ℓ} is the whole group.
  A trivial stabilizer also gives that the action is faithful.

Conventions: the group is written additively, so the action of `g` on a point is `g +ᵥ p`; a
collineation is a pair of actions, on points and on lines, that respects incidence. The group is
in `Type`, which loses nothing for finite groups.
-/

namespace OMA.S_arxiv_2107_05744_c2

/-- All sums of two elements of `S` are distinct up to order. -/
def IsSidon {G : Type} [AddCommGroup G] (S : Finset G) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
    x + y = z + w → (x = z ∧ y = w) ∨ (x = w ∧ y = z)

/-- `S` is contained in `{g | g +ᵥ p ∈ l}` for a point `p` and a line `l` with trivial stabilizers,
for an action of `G` by collineations on a finite projective plane whose number of points differs
from the order of `G` by at most `ε` times that order. -/
def ArisesFromPlane {G : Type} [AddCommGroup G] (ε : ℝ) (S : Finset G) : Prop :=
  ∃ (P L : Type) (_ : Finite P) (_ : Membership P L) (_ : Configuration.ProjectivePlane P L)
    (_ : AddAction G P) (_ : AddAction G L),
    |(Nat.card P : ℝ) - (Nat.card G : ℝ)| ≤ ε * (Nat.card G : ℝ) ∧
    (∀ (g : G) (p : P) (l : L), g +ᵥ p ∈ g +ᵥ l ↔ p ∈ l) ∧
    ∃ (p : P) (l : L),
      (∀ g : G, g +ᵥ p = p → g = 0) ∧ (∀ g : G, g +ᵥ l = l → g = 0) ∧
      ∀ g ∈ S, g +ᵥ p ∈ l

/-- Conjecture 5.1 of https://arxiv.org/abs/2107.05744. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧
      ∀ (G : Type) [AddCommGroup G] [Finite G], N ≤ Nat.card G →
        ∀ S : Finset G, IsSidon S →
          (1 - δ) * Real.sqrt (Nat.card G : ℝ) ≤ (S.card : ℝ) → ArisesFromPlane ε S := by
  sorry

end OMA.S_arxiv_2107_05744_c2
