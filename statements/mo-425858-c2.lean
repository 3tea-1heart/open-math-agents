-- corrects: mo-425858
import Mathlib

/-!
# A K3 cover over a del Pezzo surface: no embedding as a quartic

Source: https://mathoverflow.net/questions/425858
Credit: @yhay81

`V` is the blow-up of `ℙ²` at two distinct points, `S → V` the double cover branched along a
smooth curve `C` in `|-2K_V|`, and the K3 surface `S` is assumed to have Picard rank three. The
source asks (1) whether `S` can be embedded into `ℙ³`, and (2) whether the set of the numbers
`C · L`, for `L` very ample on `S` with `L² = 4`, is unbounded. It turns this into a question on
the lattice `Pic(S)`: find a primitive class `L` such that

* `L² = 4`,
* there is no `D` with `D² = 0` and `D · L = 1, 2`,
* there is no `E` with `E² = -2` and `E · L = 0`;

by a result of Saint-Donat, quoted in the source, `L` or `-L` is then very ample.

Stated here: every class `L` in the lattice `Pic(S)` with `L² = 4` is orthogonal to some `E` with
`E² = -2`. As explained below, such an `L` is not very ample. So the answer to (1) is no, and the set
in (2) is empty, hence not unbounded. In particular no class satisfies the three conditions above, and
the set of the numbers `C · L` for the classes that satisfy them is empty; both are stated as well.

Conventions. `Pic(S)` has the basis `h, e₁, e₂`, the pullbacks of the line class and of the two
exceptional curves (comments under the question note that the preimages of the three lines `e₁`, `e₂`,
`h - e₁ - e₂` form a basis). The triple `(z, x, y)` stands for `z h + x e₁ + y e₂`. Pullback to the double
cover doubles intersection numbers, so the form is `2(z z' - x x' - y y')`. In (2), `C` is read as
the ramification curve on `S`, a copy of the branch curve; its class is the pullback
`3h - e₁ - e₂` of `-K_V`. As the set is empty, the answer does not depend on this reading.

The three conditions are quoted as sufficient, but the last one is also necessary for a very ample
`L`: if `E² = -2`, then `E ≠ 0`, and `E` or `-E` is effective by Riemann-Roch, hence `E · L ≠ 0`. The
first part of the theorem says that this condition fails for every class of square 4, which rules out
an embedding.

What was wrong with the former edition: it stated only that `z² - x² - y² = 2` has infinitely many
integer solutions and none with `0 < x`, `0 < y`, `x + y < z`. It did not state the three
conditions of the source, nor the question on `C · L`. The three conditions are now stated in full,
for all classes of the lattice. The K3 surface itself, the computation of `Pic(S)` and the theorem of
Saint-Donat are not formalized; they enter only through the translation made in the source and the
remark above on the last condition.

A comment under the question already concludes that `S` has no embedding as a quartic: a very ample
class meets the three `(-2)`-curves `e₁`, `e₂`, `h - e₁ - e₂` positively, and no class of square 4
does; the asker agreed. The theorem here treats all classes of square 4: up to sign, reflections in
`(-2)`-classes bring each of them to a class orthogonal to one of these curves.
-/

namespace OMA.S_mo_425858_c2

/-- The intersection form of `Pic(S)` in the basis `h, e₁, e₂`; the triple `(z, x, y)` stands for
the class `z h + x e₁ + y e₂`. -/
def inter (u v : ℤ × ℤ × ℤ) : ℤ :=
  2 * (u.1 * v.1 - u.2.1 * v.2.1 - u.2.2 * v.2.2)

/-- The classes `L` looked for in the source: `L` is primitive, `L² = 4`, there is no `D` with
`D² = 0` and `D · L = 1, 2`, and there is no `E` with `E² = -2` and `E · L = 0`. -/
def QuarticClass (L : ℤ × ℤ × ℤ) : Prop :=
  (∀ (m : ℤ) (M : ℤ × ℤ × ℤ), L = m • M → IsUnit m) ∧
  inter L L = 4 ∧
  (¬ ∃ D, inter D D = 0 ∧ (inter D L = 1 ∨ inter D L = 2)) ∧
  (¬ ∃ E, inter E E = -2 ∧ inter E L = 0)

/-- The class `3h - e₁ - e₂` of the ramification curve, a copy of `C`, on `S`. -/
def ramification : ℤ × ℤ × ℤ := (3, -1, -1)

/-- Every class of square 4 is orthogonal to a class of square `-2` (so it is not very ample).
Hence there is no class as asked for in the source, and the set of the degrees `C · L` of such
classes is empty (so it is not unbounded). -/
theorem main :
    (∀ L, inter L L = 4 → ∃ E, inter E E = -2 ∧ inter E L = 0) ∧
      (¬ ∃ L, QuarticClass L) ∧
      {d : ℤ | ∃ L, QuarticClass L ∧ d = inter ramification L} = ∅ := by
  sorry

end OMA.S_mo_425858_c2
