-- corrects: mo-161877
import Mathlib

/-!
# Regular 7-, 8- and 9-gon cross-sections of the regular dodecahedron

Source: https://mathoverflow.net/questions/161877 (question Q1).
Credit: @yhay81

Q1 of the source asks: does there exist a regular 7-gon, 8-gon, or 9-gon cross-section of the
dodecahedron? The statement below is the full negative answer: for `n = 7, 8, 9` no plane meets
the regular dodecahedron in a regular `n`-gon.

The former edition stated only that the dihedral group of order 8 does not embed into `C₂ × A₅`,
which belongs to a side discussion in the comments and is neither of the two questions.

Conventions.
* The dodecahedron is the solid one, given as the intersection of the 12 half-spaces
  `⟪± axis i, x⟫ ≤ 1`, where the 12 vectors `± axis i` are the vertices `(0, ±1, ±φ)`,
  `(±1, ±φ, 0)`, `(±φ, 0, ±1)` of a regular icosahedron (`φ` is the golden ratio). Its size and
  position do not matter, because the plane and the polygon are arbitrary.
* A plane is `{x | ⟪m, x⟫ = h}` with `m ≠ 0`.
* A regular `n`-gon is the convex hull of `n` equally spaced points on a circle of radius `r > 0`
  with centre `c`, in the plane through `c` spanned by the orthonormal pair `u, v`.

Q2 of the source (Platonic solids as sections of regular 4-polytopes) is a separate question and
is not treated here.
-/

namespace OMA.S_mo_161877_c2

open scoped InnerProductSpace

/-- Euclidean 3-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The six face axes of the dodecahedron: the 12 vectors `± axis i` are the vertices of a regular
icosahedron. -/
noncomputable def axis : Fin 6 → E3 :=
  ![!₂[0, 1, Real.goldenRatio], !₂[0, 1, -Real.goldenRatio],
    !₂[1, Real.goldenRatio, 0], !₂[1, -Real.goldenRatio, 0],
    !₂[Real.goldenRatio, 0, 1], !₂[Real.goldenRatio, 0, -1]]

/-- The solid regular dodecahedron, as the intersection of its 12 face half-spaces. -/
def dodecahedron : Set E3 := {x | ∀ i, |⟪axis i, x⟫_ℝ| ≤ 1}

/-- The solid regular `n`-gon with centre `c` and circumradius `r` in the plane `c + span {u, v}`,
with one vertex at `c + r • u`. -/
noncomputable def regularPolygon (n : ℕ) (c u v : E3) (r : ℝ) : Set E3 :=
  convexHull ℝ (Set.range fun k : Fin n =>
    c + (r * Real.cos (2 * Real.pi * k / n)) • u + (r * Real.sin (2 * Real.pi * k / n)) • v)

/-- No plane section of the regular dodecahedron is a regular 7-gon, 8-gon or 9-gon. -/
theorem main : ∀ n : ℕ, n = 7 ∨ n = 8 ∨ n = 9 →
    ¬ ∃ (m : E3) (h : ℝ) (c u v : E3) (r : ℝ),
      m ≠ 0 ∧ 0 < r ∧ Orthonormal ℝ ![u, v] ∧
        dodecahedron ∩ {x | ⟪m, x⟫_ℝ = h} = regularPolygon n c u v r := by
  sorry

end OMA.S_mo_161877_c2
