-- corrects: mse-100293
import Mathlib

/-!
# Tiling with polyominos

Source: https://math.stackexchange.com/questions/100293
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox (original statement).

Prove or disprove: if a polyomino `P` tiles the plane, then copies of `P` exactly tile some larger
polyomino `Q` that also tiles the plane. Copies may be translated and rotated (not reflected).

Correction (second reading): the previous version only stated that a scaled L triomino and its
half-turn make a `3n × 2n` rectangle that tiles the lattice by translations, one elementary family.
The question is about every polyomino that tiles the plane. Here cells are points of `ℤ × ℤ`
(the unit square with lower left corner `(x, y)`); a polyomino is a nonempty finite set of cells,
connected through cells sharing a side (holes allowed, as in the question's definition); a copy
is the image under one of the four rotations by quarter turns followed by a translation; a region
`R` is tiled by copies of `P` when every cell of `R` lies in exactly one tile of a family of copies
contained in `R` (an exact cover). "Larger" means more cells. A disproof is a polyomino that tiles
the plane while no larger polyomino tiled by it tiles the plane.
-/

namespace OMA.S_mse_100293_c2

/-- Two cells share a side. -/
def Adj (a b : ℤ × ℤ) : Prop :=
  |a.1 - b.1| + |a.2 - b.2| = 1

/-- A polyomino: a nonempty finite set of cells, connected side to side. -/
def IsPolyomino (P : Finset (ℤ × ℤ)) : Prop :=
  P.Nonempty ∧ ∀ a ∈ P, ∀ b ∈ P,
    Relation.ReflTransGen (fun c d => c ∈ P ∧ d ∈ P ∧ Adj c d) a b

/-- Rotation of the lattice by a quarter turn about the origin. -/
def rot90 (c : ℤ × ℤ) : ℤ × ℤ := (-c.2, c.1)

/-- `A` is a copy of `P`: a rotation of `P` by `k` quarter turns, then a translation by `v`. -/
def IsCopy (P A : Finset (ℤ × ℤ)) : Prop :=
  ∃ (k : ℕ) (v : ℤ × ℤ), A = P.image (fun c => rot90^[k] c + v)

/-- The region `R` is tiled exactly by copies of `P`. -/
def TilesBy (P : Finset (ℤ × ℤ)) (R : Set (ℤ × ℤ)) : Prop :=
  ∃ T : Set (Finset (ℤ × ℤ)), (∀ A ∈ T, IsCopy P A ∧ (↑A : Set (ℤ × ℤ)) ⊆ R) ∧
    ∀ c ∈ R, ∃! A, A ∈ T ∧ c ∈ A

theorem main : ∀ P : Finset (ℤ × ℤ), IsPolyomino P → TilesBy P Set.univ →
    ∃ Q : Finset (ℤ × ℤ), IsPolyomino Q ∧ P.card < Q.card ∧ TilesBy P ↑Q ∧
      TilesBy Q Set.univ := by
  sorry

end OMA.S_mse_100293_c2
