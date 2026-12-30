import Mathlib

/-!
# Derived linear dual of Banach space(Frechet space) in condensed $\mathbb{R}$ vector space

Source: https://mathoverflow.net/questions/492013
Credit: @SirMacke

This states Question 2 of the source: are the derived internal duals `RHom(V, ℝ)` of nuclear Fréchet
spaces `V`, taken in condensed `ℝ`-vector spaces, concentrated in degree `0`? (Question 1, on Banach
and Smith spaces, is answered in the source itself. The gaseous and `p`-liquid variants are not
stated here.)

Conventions.
* Condensed sets are sheaves on `CompHaus.{0}` for the coherent topology, as in Mathlib. Condensed
  `ℝ`-vector spaces are sheaves of modules over the condensed ring `S ↦ C(S, ℝ)`. They are not the
  objects of Mathlib's `CondensedMod ℝ`, where the ring is discrete.
* A topological vector space `V` gives the condensed vector space `S ↦ C(S, V)`.
* The internal `Ext^i(M, N)` is the sheafification of `S ↦ Ext^i(M|_S, N|_S)`, with `Ext` taken in
  sheaves of modules on the slice site over `S`. Extremally disconnected `S` form a basis on which
  covers split, so it vanishes iff `Ext^i(M|_S, N|_S) = 0` for all extremally disconnected `S`.

Remark. In a comment on the source, P. Scholze writes that the question is probably independent of
ZFC, and that he expects a negative answer under the continuum hypothesis.
-/

open CategoryTheory Opposite Filter Topology

namespace OMA.S_mo_492013

/-- Nuclearity (Grothendieck): for every continuous seminorm `p` there is a continuous seminorm `q`
such that the canonical map from `V_q` to the completion of `V_p` is a nuclear operator, that is
`x = ∑ c n * f n x • y n` for the seminorm `p`, with `c` absolutely summable, the functionals `f n`
bounded by `q`, and the vectors `y n` in the unit ball of `p`. (Vectors of the completion can be
expanded in absolutely convergent series from `V`, so taking `y n` in `V` loses nothing.) -/
def IsNuclearTVS (V : Type*) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] : Prop :=
  ∀ p : Seminorm ℝ V, Continuous p → ∃ q : Seminorm ℝ V, Continuous q ∧
    ∃ (c : ℕ → ℝ) (f : ℕ → V →L[ℝ] ℝ) (y : ℕ → V),
      Summable (fun n => |c n|) ∧ (∀ n x, |f n x| ≤ q x) ∧ (∀ n, p (y n) ≤ 1) ∧
      ∀ x, Tendsto (fun N => p (x - ∑ n ∈ Finset.range N, (c n * f n x) • y n)) atTop (𝓝 0)

/-- The presheaf of rings `S ↦ C(S, ℝ)` on compact Hausdorff spaces. -/
noncomputable def realPresheaf : CompHaus.{0}ᵒᵖ ⥤ RingCat.{1} where
  obj S := RingCat.of C(S.unop, ULift.{1} ℝ)
  map {S T} g := RingCat.ofHom
    (R := C(S.unop, ULift.{1} ℝ)) (S := C(T.unop, ULift.{1} ℝ))
    { toFun := fun h => h.comp g.unop.hom.hom
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The condensed ring `ℝ`. -/
noncomputable def condensedReal : Sheaf (coherentTopology CompHaus.{0}) RingCat.{1} where
  obj := realPresheaf
  property := by
    refine (Presheaf.isSheaf_iff_isSheaf_forget _ _ (CategoryTheory.forget RingCat.{1})).2 ?_
    exact (TopCat.toCondensedSet.{0} (TopCat.of (ULift.{1} ℝ))).property

section
variable (V : Type 1) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

/-- The presheaf of abelian groups `S ↦ C(S, V)`. -/
noncomputable def abPresheaf : CompHaus.{0}ᵒᵖ ⥤ AddCommGrpCat.{1} where
  obj S := AddCommGrpCat.of C(S.unop, V)
  map {S T} g := AddCommGrpCat.ofHom (X := C(S.unop, V)) (Y := C(T.unop, V))
    { toFun := fun h => h.comp g.unop.hom.hom
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `C(S, ℝ)` acts on `C(S, V)` pointwise. -/
noncomputable instance (S : CompHaus.{0}ᵒᵖ) :
    Module (condensedReal.obj.obj S) ((abPresheaf V).obj S) :=
  inferInstanceAs (Module C(S.unop, ULift.{1} ℝ) C(S.unop, V))

/-- `S ↦ C(S, V)` as a presheaf of modules over the condensed ring `ℝ`. -/
noncomputable def modPresheaf : PresheafOfModules.{1} condensedReal.obj :=
  PresheafOfModules.ofPresheaf (abPresheaf V) (fun _ _ _ _ _ => rfl)

/-- The condensed `ℝ`-vector space attached to a topological vector space `V`. -/
noncomputable def condensedModule : SheafOfModules.{1} condensedReal where
  val := modPresheaf V
  isSheaf := by
    refine (Presheaf.isSheaf_iff_isSheaf_forget _ _ (CategoryTheory.forget AddCommGrpCat.{1})).2 ?_
    exact (TopCat.toCondensedSet.{0} (TopCat.of V)).property

end

/-- The internal `Ext^i(M, N)` of condensed `ℝ`-vector spaces is zero (see the header). -/
def InternalExtVanishes (M N : SheafOfModules.{1} condensedReal) (i : ℕ) : Prop :=
  ∀ S : CompHaus.{0}, ExtremallyDisconnected S →
    haveI := HasExt.standard (SheafOfModules.{1} (condensedReal.over S))
    Subsingleton (Abelian.Ext (M.over S) (N.over S) i)

/-- For every nuclear Fréchet space `V` (complete, metrizable, locally convex, nuclear), the derived
internal dual of `V` in condensed `ℝ`-vector spaces is concentrated in degree `0`. -/
theorem main :
    ∀ (V : Type 1) [AddCommGroup V] [Module ℝ V] [UniformSpace V] [IsUniformAddGroup V]
      [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V] [FirstCountableTopology V]
      [CompleteSpace V], IsNuclearTVS V →
      ∀ i : ℕ, 0 < i →
        InternalExtVanishes (condensedModule V) (SheafOfModules.unit condensedReal) i := by
  sorry

end OMA.S_mo_492013
