-- corrects: mo-55954
import Mathlib

/-!
# The spectrum of the algebra of sections of the bundle of fibrewise functions

Source: https://mathoverflow.net/questions/55954 (asked by Rasmus)
Credit: @yhay81

The source takes compact Hausdorff spaces `B` and `F`, a fibre bundle `p : E → B` with fibre `F`, and the
bundle `E'` over `B` with fibre `C(F, ℂ)` glued from the cocycle of `E` through `Homeo(F) ≅ Aut(C(F, ℂ))`.
It asks for the spectrum of the algebra `Γ(B, E')` of continuous sections of `E'` with pointwise
operations, and says that the trivial bundle suggests the answer `E`.

The statement: for every family of charts of `E` whose base sets cover `B`, the continuous sections of `E'` form a
commutative C*-algebra with the pointwise operations and the norm `‖s‖ = sup_b ‖s b‖`, and its spectrum
(the space of characters with the weak-* topology) is homeomorphic to `E`, the point `x` of `E`
corresponding to the character `s ↦ s(p x)(x)`.

The former edition is Gelfand duality for an arbitrary commutative unital C*-algebra; it mentions
neither the bundle nor `Γ(B, E')`, and does not identify the spectrum.

Conventions. `E` is any topological space with a map `p` to `B` and local trivialisations `e i` whose
base sets cover `B`; `idx b` is the index of a chart around `b`. `E'` is Mathlib's `FiberBundleCore`
with the same base sets, in which an element of the fibre over `b` is written as a function on `F` by
means of the chart `e (idx b)`; the operations do not depend on this choice, since changes of
coordinates act by composition with a homeomorphism of `F`. The function `f_s(x) = s(p x)(x)` on `E` attached to a section `s` is
the one in the comment of user1688, who also describes the inverse map from `C(E)` to `Γ(B, E')`.
-/

namespace OMA.S_mo_55954_c2

open Topology Bundle

universe u v w z

variable {B : Type u} {F : Type v} {E : Type w} {ι : Type z}
  [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace E] {p : E → B}

open Classical in
/-- The bundle `E'` with fibre `C(F, ℂ)`: over the overlap of the charts `i` and `j` the change of
coordinates from `i` to `j` is `φ ↦ φ ∘ g`, where `g : F ≃ₜ F` is the change of coordinates of `E` from
`j` to `i` (outside the overlap the value plays no role). -/
noncomputable def functionBundle [CompactSpace F] (e : ι → Trivialization F p) (idx : B → ι)
    (hidx : ∀ b, b ∈ (e (idx b)).baseSet) : FiberBundleCore ι B C(F, ℂ) where
  baseSet i := (e i).baseSet
  isOpen_baseSet i := (e i).open_baseSet
  indexAt := idx
  mem_baseSet_at := hidx
  coordChange i j b φ :=
    if h : b ∈ (e i).baseSet ∧ b ∈ (e j).baseSet then
      φ.comp ((e j).coordChangeHomeomorph (e i) h.2 h.1 : C(F, F))
    else φ
  coordChange_self i b hb φ := by
    ext y
    simp [hb]
  continuousOn_coordChange i j := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h1 : Continuous fun q : ↥(((e i).baseSet ∩ (e j).baseSet) ×ˢ (Set.univ : Set C(F, ℂ))) × F =>
        (e j).toOpenPartialHomeomorph.symm (q.1.1.1, q.2) :=
      (e j).toOpenPartialHomeomorph.continuousOn_symm.comp_continuous (by fun_prop)
        fun q => (e j).mem_target.2 q.1.2.1.2
    have h2 : Continuous fun q : ↥(((e i).baseSet ∩ (e j).baseSet) ×ˢ (Set.univ : Set C(F, ℂ))) × F =>
        (e j).coordChange (e i) q.1.1.1 q.2 :=
      continuous_snd.comp ((e i).toOpenPartialHomeomorph.continuousOn.comp_continuous h1 fun q => by
        rw [(e i).mem_source, (e j).proj_symm_apply' q.1.2.1.2]
        exact q.1.2.1.1)
    have h3 : Continuous fun q : ↥(((e i).baseSet ∩ (e j).baseSet) ×ˢ (Set.univ : Set C(F, ℂ))) × F =>
        q.1.1.2 ((e j).coordChange (e i) q.1.1.1 q.2) := by fun_prop
    refine h3.congr fun q => ?_
    have hq : q.1.1.1 ∈ (e i).baseSet ∧ q.1.1.1 ∈ (e j).baseSet := q.1.2.1
    simp [Function.uncurry, hq]
  coordChange_comp i j k b hb φ := by
    obtain ⟨⟨hi, hj⟩, hk⟩ := hb
    ext y
    simp [hi, hj, hk, Trivialization.coordChange_coordChange]

/-- `Γ(B, E')`: the continuous sections of `E'`. -/
def Sections [CompactSpace F] (e : ι → Trivialization F p) (idx : B → ι)
    (hidx : ∀ b, b ∈ (e (idx b)).baseSet) : Type (max u v) :=
  {s : ∀ b, (functionBundle e idx hidx).Fiber b //
    Continuous fun b => (⟨b, s b⟩ : (functionBundle e idx hidx).TotalSpace)}

/-- The value `s b` of a section, as a function on `F` in the chart `e (idx b)`. -/
def Sections.val [CompactSpace F] {e : ι → Trivialization F p} {idx : B → ι}
    {hidx : ∀ b, b ∈ (e (idx b)).baseSet} (s : Sections e idx hidx) (b : B) : C(F, ℂ) :=
  s.1 b

/-- The number `s(p x)(x)`: the section `s` at the point `p x`, evaluated at the point `x` of the fibre
of `E` over `p x`. -/
noncomputable def Sections.eval [CompactSpace F] {e : ι → Trivialization F p} {idx : B → ι}
    {hidx : ∀ b, b ∈ (e (idx b)).baseSet} (s : Sections e idx hidx) (x : E) : ℂ :=
  s.val (p x) (e (idx (p x)) x).2

theorem main : ∀ (B : Type u) (F : Type v) (E : Type w) (ι : Type z)
    [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [TopologicalSpace F] [CompactSpace F] [T2Space F] [TopologicalSpace E]
    (p : E → B) (e : ι → Trivialization F p) (idx : B → ι)
    (hidx : ∀ b, b ∈ (e (idx b)).baseSet),
    ∃ _ : CommCStarAlgebra (Sections e idx hidx),
      (∀ b, (1 : Sections e idx hidx).val b = 1) ∧
      (∀ (s t : Sections e idx hidx) (b : B), (s + t).val b = s.val b + t.val b) ∧
      (∀ (s t : Sections e idx hidx) (b : B), (s * t).val b = s.val b * t.val b) ∧
      (∀ (c : ℂ) (s : Sections e idx hidx) (b : B), (c • s).val b = c • s.val b) ∧
      (∀ (s : Sections e idx hidx) (b : B), (star s).val b = star (s.val b)) ∧
      (∀ s : Sections e idx hidx, ‖s‖ = ⨆ b, ‖s.val b‖) ∧
      ∃ Φ : E ≃ₜ WeakDual.characterSpace ℂ (Sections e idx hidx),
        ∀ (x : E) (s : Sections e idx hidx), Φ x s = s.eval x := by
  sorry

end OMA.S_mo_55954_c2
