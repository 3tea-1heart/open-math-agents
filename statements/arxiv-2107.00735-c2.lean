-- corrects: arxiv-2107.00735
import Mathlib

/-!
# Derived length is at most the number of codegrees (solvable case)

Source: https://arxiv.org/abs/2107.00735
Credit: @max-otc (first edition of this statement)

Conjecture: for every finite solvable group G, dl(G) ≤ |cod(G)|, where cod(G) is the set of codegrees
|G : ker χ| / χ(1) of complex irreducible characters χ, with ker χ = {g | χ(g) = χ(1)}.

What was wrong with the former edition. It divided by the order of the centre
Z(χ) = {g | |χ(g)| = χ(1)} instead of the kernel. The source (v1, page 1) defines
cod(χ) = |G : Ker(χ)| / χ(1). The two sets differ: for the quaternion group of order 8 they are
{1, 2, 4} with the kernel and {1, 2} with the centre.

Conventions: irreducible characters are those of simple objects of FDRep ℂ G; the codegree is
taken in ℚ; dl(G) is the least n with derivedSeries G n = ⊥; solvability is stated explicitly
as the existence of n with derivedSeries G n = ⊥. The equality χ(g) = χ(1) is taken in ℂ.
Not stated here: the partial results of the paper. (The arXiv listing withdraws the paper in v2
for a mistake in a lemma; the conjecture itself is not affected.)
-/

namespace OMA.S_arxiv_2107_00735_c2

/-- Derived length: least `n` with the `n`-th derived subgroup trivial. -/
noncomputable def dl (G : Type) [Group G] : ℕ :=
  sInf {n : ℕ | derivedSeries G n = ⊥}

/-- The set of codegrees `|G : ker χ| / χ(1)` over irreducible complex characters `χ`. -/
def codegrees (G : Type) [Group G] : Set ℚ :=
  {q | ∃ V : FDRep ℂ G, CategoryTheory.Simple V ∧
    q = (Nat.card G : ℚ) /
      ((Nat.card {g : G // V.character g = (Module.finrank ℂ V : ℂ)} : ℚ) *
        (Module.finrank ℂ V : ℚ))}

/-- For every finite solvable group, `dl G ≤ |cod G|`. -/
theorem main : ∀ (G : Type) [Group G] [Finite G], (∃ n : ℕ, derivedSeries G n = ⊥) →
    dl G ≤ (codegrees G).ncard := by
  sorry

end OMA.S_arxiv_2107_00735_c2
