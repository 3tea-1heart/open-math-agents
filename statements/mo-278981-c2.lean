-- corrects: mo-278981
import Mathlib

/-!
# Does the determinant restrict to an 8th power on an embedded copy of H_3(O)?

Source: https://mathoverflow.net/questions/278981

The source asks, "More precisely", whether there is an embedding
H_3(O) ↪ S^2 ℝ^24 ⊂ End(ℝ^24) such that the determinant on End(ℝ^24) restricts to the 8th power
of the determinant of H_3(O). The next paragraph says that what is asked is "considerably weaker"
than an embedding *as an algebra*: "I just want an embedding of vector spaces
H_3(O) ↪ End(ℝ^24)" with the same determinant identity. That paragraph contrasts algebra maps
with linear maps; it does not say that symmetry is dropped, but it names End(ℝ^24) rather than
S^2 ℝ^24. The examples of the post (complex and quaternionic Hermitian matrices) land in the
symmetric matrices, and so does the H_2(O) construction the author describes in the comments.
The catalogue statement takes the symmetric version as the main question and lists the version
without symmetry as a weaker version "also accepted by the source".

Stated here: the symmetric version, an injective ℝ-linear map whose values are symmetric
matrices. It implies the version without symmetry. The version without symmetry is not stated,
because the source does not clearly make it the question; whether a solution of it would be
accepted is left to the maintainers.

The statement on main only checks the complex example of the post, det(H_real) = (det H)^2.

Model: an octonion is a pair of quaternions (Cayley–Dickson), with
(a, b)(c, d) = (a c − d* b, d a + b c*), conjugate (a, b)* = (a*, −b), real part re(a), and
norm square N(o) = re(o* o).
H_3(O) consists of matrices [[a, z, y*], [z*, b, x], [y, x*, c]] with a, b, c real and x, y, z
octonions, encoded by the 27 real coordinates (a, b, c, x, y, z). Its determinant is the cubic
  a b c − a N(x) − b N(y) − c N(z) + 2 re((x y) z).
The embedding is an injective ℝ-linear map into the symmetric 24 × 24 real matrices.
-/

namespace OMA.S_mo_278981_c2

/-- Octonions as pairs of real quaternions. -/
abbrev Oct : Type := Quaternion ℝ × Quaternion ℝ

/-- Cayley–Dickson product. -/
noncomputable def omul (u v : Oct) : Oct :=
  (u.1 * v.1 - star v.2 * u.2, v.2 * u.1 + u.2 * star v.1)

/-- Octonion conjugate. -/
noncomputable def oconj (u : Oct) : Oct := (star u.1, -u.2)

/-- Real part of an octonion. -/
noncomputable def ore (u : Oct) : ℝ := u.1.re

/-- Squared norm of an octonion. -/
noncomputable def onormSq (u : Oct) : ℝ := ore (omul (oconj u) u)

/-- An element of H_3(O), by its 27 real coordinates: a, b, c and the octonions x, y, z. -/
abbrev Alb : Type := ℝ × ℝ × ℝ × Oct × Oct × Oct

/-- The determinant (cubic form) of the Hermitian octonionic matrix
[[a, z, y*], [z*, b, x], [y, x*, c]]. -/
noncomputable def albDet (A : Alb) : ℝ :=
  A.1 * A.2.1 * A.2.2.1 - A.1 * onormSq A.2.2.2.1 - A.2.1 * onormSq A.2.2.2.2.1
    - A.2.2.1 * onormSq A.2.2.2.2.2
    + 2 * ore (omul (omul A.2.2.2.1 A.2.2.2.2.1) A.2.2.2.2.2)

theorem main : ∃ ι : Alb → Matrix (Fin 24) (Fin 24) ℝ,
    Function.Injective ι ∧
    (∀ A B : Alb, ι (A + B) = ι A + ι B) ∧
    (∀ (t : ℝ) (A : Alb), ι (t • A) = t • ι A) ∧
    (∀ A : Alb, (ι A).IsSymm) ∧
    ∀ A : Alb, (ι A).det = (albDet A) ^ 8 := by
  sorry

end OMA.S_mo_278981_c2
