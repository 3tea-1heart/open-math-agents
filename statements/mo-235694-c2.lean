-- corrects: mo-235694
import Mathlib

/-!
# A locally compact Hausdorff group with continuous left translations only

Source: https://mathoverflow.net/questions/235694
Credit: @yhay81

The question. Ellis proved that a locally compact Hausdorff topology on a group for which left and
right multiplication are separately continuous is a group topology. The post asks for nice examples
of locally compact Hausdorff topologies on groups such that
(i) left multiplication is continuous but right multiplication is not;
(ii) left multiplication is continuous but the inverse map is not.

What was wrong with the former edition. It stated only a side remark from the comments (any two of
left continuity, right continuity and continuity of inversion imply the third) and left out the
requested examples.

Stated here. One explicit example that serves for both (i) and (ii), and is metrizable as well.
The group is the group of orientation preserving affine maps `x ↦ a * x + b` of the real line, with
`a > 0`, under composition. The topology is the one in which the slope `a` carries the usual
topology and the translation part `b` carries the discrete topology. So the space is a disjoint
union of open half-lines, one for each real number `b`.

Conventions. As in the post, continuity of left (right) multiplication is meant separately: each
left translation `x ↦ g * x` (each right translation `x ↦ x * g`) is continuous. Hence right
multiplication fails to be continuous when some right translation is discontinuous.
The word nice has no precise meaning; it is answered by naming the example explicitly instead of
only asserting that some example exists.

The example is an instance of a construction described by YCor in a comment under
https://mathoverflow.net/questions/158299 (the question whose answer is linked in a comment by
Ramiro de la Vega under this post): for a closed subgroup `F` of a topological group `H`, declare
the left cosets of `F` open, each with the topology of `F`. Here `H` is the group of maps
`x ↦ a * x + b` with `a > 0` in its usual topology, and `F` is the group of dilations `x ↦ a * x`;
the left cosets of `F` are the sets of maps with a fixed `b`. Comments under this post name other
examples.
-/

namespace OMA.S_mo_235694_c2

/-- The affine map `x ↦ slope * x + shift` of the real line, with positive slope. -/
structure Aff where
  slope : ℝ
  shift : ℝ
  slope_pos : 0 < slope

/-- The group structure is composition of maps:
`a * (a' * x + b') + b = (a * a') * x + (a * b' + b)`, the identity map is `1 * x + 0`, and the
inverse of `a * x + b` is `a⁻¹ * x + (-(a⁻¹ * b))`. -/
noncomputable instance : Group Aff where
  mul f g := ⟨f.slope * g.slope, f.slope * g.shift + f.shift, mul_pos f.slope_pos g.slope_pos⟩
  one := ⟨1, 0, one_pos⟩
  inv f := ⟨f.slope⁻¹, -(f.slope⁻¹ * f.shift), inv_pos.mpr f.slope_pos⟩
  mul_assoc f g h := (Aff.mk.injEq ..).mpr
    ⟨mul_assoc f.slope g.slope h.slope,
      show f.slope * g.slope * h.shift + (f.slope * g.shift + f.shift) =
        f.slope * (g.slope * h.shift + g.shift) + f.shift by ring⟩
  one_mul f := (Aff.mk.injEq ..).mpr
    ⟨one_mul f.slope, show 1 * f.shift + 0 = f.shift by ring⟩
  mul_one f := (Aff.mk.injEq ..).mpr
    ⟨mul_one f.slope, show f.slope * 0 + f.shift = f.shift by ring⟩
  inv_mul_cancel f := (Aff.mk.injEq ..).mpr
    ⟨inv_mul_cancel₀ f.slope_pos.ne',
      show f.slope⁻¹ * f.shift + -(f.slope⁻¹ * f.shift) = 0 by ring⟩

/-- The topology: the coarsest one for which the slope is continuous into `ℝ` with its usual
topology and the shift is continuous into `ℝ` with the discrete topology `⊥`. In other words, the
subspace topology from `ℝ × (ℝ with the discrete topology)`. -/
instance : TopologicalSpace Aff :=
  TopologicalSpace.induced Aff.slope inferInstance ⊓ TopologicalSpace.induced Aff.shift ⊥

/-- The group `Aff` with the topology above is locally compact, Hausdorff and metrizable, all its
left translations are continuous, but (i) some right translation is not continuous, and
(ii) inversion is not continuous. -/
theorem main :
    LocallyCompactSpace Aff ∧ T2Space Aff ∧ TopologicalSpace.MetrizableSpace Aff ∧
      (∀ g : Aff, Continuous fun x : Aff => g * x) ∧
      (∃ g : Aff, ¬ Continuous fun x : Aff => x * g) ∧
      ¬ Continuous fun x : Aff => x⁻¹ := by
  sorry

end OMA.S_mo_235694_c2
