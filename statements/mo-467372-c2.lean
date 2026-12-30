-- corrects: mo-467372
import Mathlib

/-!
# Quillen's canonical presentation of a bisimplicial space, and its three realisations

Source: https://mathoverflow.net/questions/467372
Credit: @yhay81

The question. Quillen claims that every bisimplicial space `T` has a canonical presentation
`∐ h^{r's'} × T_{rs} ⇉ ∐ h^{rs} × T_{rs} → T`, with the first coproduct over the arrows
`(r, s) → (r', s')`, `h^{rs} = Hom_Δ(-, r) × Hom_Δ(-, s)` and discrete hom-sets. The asker wants a
proof that this is a coequalizer diagram. The claim is used for a lemma: the simplicial spaces
`p ↦ T_{pp}`, `p ↦ |q ↦ T_{pq}|` and `q ↦ |p ↦ T_{pq}|` have the same realisation.

This edition states both, for every `T`: the diagram, with the explicit maps `d₀`, `d₁` and `aug`,
is a coequalizer in the category of bisimplicial spaces; and the realisation of the diagonal is
homeomorphic to each of the two iterated realisations. The coequalizer is what the asker asks for;
the lemma is added because it is the purpose of the presentation.

The former edition states that each space `T(b)` is the colimit of the spaces `T(j)` over the
arrows `b ⟶ j`. The bisimplicial spaces `h^{rs} × T_{rs}`, their coproducts, the coequalizer
diagram and the realisations do not occur in it.

Conventions. Spaces are arbitrary topological spaces with the usual product topology. In the first
coproduct an arrow `a : (r, s) ⟶ (r', s')` is one of `Δ × Δ`, so its summand is `h^{rs} × T_{r's'}`;
the summand
`h^{r's'} × T_{rs}` of the source is the same family with arrows read in the opposite category.

The answer by David White names references for the coequalizer claim and for the lemma.
Not treated: the request for a copy of Tornehave's paper.
-/

namespace OMA.S_mo_467372_c2

open CategoryTheory CategoryTheory.Limits Opposite

universe u

/-- A bisimplicial space: a contravariant functor from `Δ × Δ` to topological spaces. -/
abbrev BiSpace := (SimplexCategory × SimplexCategory)ᵒᵖ ⥤ TopCat.{u}

/-- The bisimplicial space `h^{rs} = Hom_Δ(-, r) × Hom_Δ(-, s)`, `j = (r, s)`,
with discrete hom-sets. -/
def h (j : SimplexCategory × SimplexCategory) : BiSpace.{u} :=
  yoneda.obj j ⋙ uliftFunctor.{u} ⋙ TopCat.discrete

/-- The bisimplicial space `h^{rs} × A` for a space `A`, `j = (r, s)`. -/
def hProd (j : SimplexCategory × SimplexCategory) (A : TopCat.{u}) : BiSpace.{u} where
  obj b := TopCat.of ((h j).obj b × A)
  map f := TopCat.ofHom (((h j).map f).hom.prodMap (ContinuousMap.id A))

/-- The map `h^{rs} ⟶ h^{r's'}`, `f ↦ a ∘ f`, for `a : (r, s) ⟶ (r', s')`. -/
def hMap {j k : SimplexCategory × SimplexCategory} (a : j ⟶ k) : h.{u} j ⟶ h.{u} k :=
  Functor.whiskerRight (yoneda.map a) (uliftFunctor.{u} ⋙ TopCat.discrete)

/-- The map `h^{rs} × A ⟶ h^{r's'} × B` given by `a : (r, s) ⟶ (r', s')` and `g : A ⟶ B`. -/
def hProdMap {j k : SimplexCategory × SimplexCategory} (a : j ⟶ k) {A B : TopCat.{u}}
    (g : A ⟶ B) : hProd j A ⟶ hProd k B where
  app b := TopCat.ofHom (((hMap a).app b).hom.prodMap g.hom)
  naturality b c f := by
    ext y
    exact Prod.ext (congrArg (fun m => m y.1) ((hMap.{u} a).naturality f)) rfl

/-- The evaluation map `h^{rs} × T_{rs} ⟶ T`, `(f, x) ↦ T(f)(x)`. -/
def ev (T : BiSpace.{u}) (j : SimplexCategory × SimplexCategory) :
    hProd j (T.obj (op j)) ⟶ T where
  app b := TopCat.ofHom
    ⟨fun y => T.map (Quiver.Hom.op y.1.down) y.2, by
      have : DiscreteTopology ((h.{u} j).obj b) := ⟨rfl⟩
      exact continuous_prod_of_discrete_left.2 fun f => (T.map (Quiver.Hom.op f.down)).hom.continuous⟩
  naturality b c f := by
    ext y
    exact congrArg (fun m => m y.2) (T.map_comp (Quiver.Hom.op y.1.down) f)

/-- The middle term `∐_{(r,s)} h^{rs} × T_{rs}`. -/
noncomputable def gen (T : BiSpace.{u}) : BiSpace.{u} :=
  ∐ fun j : SimplexCategory × SimplexCategory => hProd j (T.obj (op j))

/-- The left term: the coproduct of `h^{rs} × T_{r's'}` over all arrows
`a : (r, s) ⟶ (r', s')` of `Δ × Δ`. -/
noncomputable def rel (T : BiSpace.{u}) : BiSpace.{u} :=
  ∐ fun a : Arrow (SimplexCategory × SimplexCategory) => hProd a.left (T.obj (op a.right))

/-- The first of the two parallel maps, `(f, x) ↦ (a ∘ f, x)` on the summand of `a`. -/
noncomputable def d₀ (T : BiSpace.{u}) : rel T ⟶ gen T :=
  Sigma.desc fun a => hProdMap a.hom (𝟙 _) ≫
    Sigma.ι (fun j : SimplexCategory × SimplexCategory => hProd j (T.obj (op j))) a.right

/-- The second of the two parallel maps, `(f, x) ↦ (f, T(a)(x))` on the summand of `a`. -/
noncomputable def d₁ (T : BiSpace.{u}) : rel T ⟶ gen T :=
  Sigma.desc fun a => hProdMap (𝟙 _) (T.map a.hom.op) ≫
    Sigma.ι (fun j : SimplexCategory × SimplexCategory => hProd j (T.obj (op j))) a.left

/-- The map `∐_{(r,s)} h^{rs} × T_{rs} ⟶ T`, `(f, x) ↦ T(f)(x)`. -/
noncomputable def aug (T : BiSpace.{u}) : gen T ⟶ T :=
  Sigma.desc (ev T)

/-- The identifications `(X(f)(x), t) ~ (x, f_*(t))` on `∐_n X_n × Δ^n`. -/
def RealRel (X : SimplicialObject TopCat.{u})
    (y z : Σ n : SimplexCategory, X.obj (op n) × stdSimplex ℝ (Fin (n.len + 1))) : Prop :=
  ∃ f : y.1 ⟶ z.1, y.2.1 = X.map f.op z.2.1 ∧ z.2.2 = stdSimplex.map f y.2.2

/-- The geometric realisation of a simplicial space: the quotient space of `∐_n X_n × Δ^n`
by the equivalence relation generated by `RealRel`. -/
def real : SimplicialObject TopCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (Quot (RealRel X))
  map {X Y} φ := TopCat.ofHom
    ⟨Quot.map (fun y => ⟨y.1, φ.app (op y.1) y.2.1, y.2.2⟩) (by
      rintro ⟨n, x, t⟩ ⟨m, y, s⟩ ⟨f, h₁, h₂⟩
      refine ⟨f, ?_, h₂⟩
      dsimp only at h₁ ⊢
      rw [h₁]
      exact congrArg (fun m => m y) (φ.naturality f.op)), by
      refine continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun n => ?_))
      exact continuous_sigmaMk.comp
        (((φ.app (op n)).hom.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  map_id X := by
    ext y
    induction y using Quot.ind
    rfl
  map_comp φ ψ := by
    ext y
    induction y using Quot.ind
    rfl

/-- The diagonal simplicial space `p ↦ T_{pp}`. -/
def diagonal (T : BiSpace.{u}) : SimplicialObject TopCat.{u} :=
  (Functor.diag SimplexCategory).op ⋙ T

/-- `T` as a simplicial object in simplicial spaces, `p ↦ (q ↦ T_{pq})`. -/
def rows (T : BiSpace.{u}) : SimplexCategoryᵒᵖ ⥤ SimplicialObject TopCat.{u} :=
  Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ T)

/-- `T` as a simplicial object in simplicial spaces, `q ↦ (p ↦ T_{pq})`. -/
def columns (T : BiSpace.{u}) : SimplexCategoryᵒᵖ ⥤ SimplicialObject TopCat.{u} :=
  (rows T).flip

theorem main : ∀ T : BiSpace.{u},
    (∃ w : d₀ T ≫ aug T = d₁ T ≫ aug T, Nonempty (IsColimit (Cofork.ofπ (aug T) w))) ∧
    Nonempty (real.obj (diagonal T) ≅ real.obj (rows T ⋙ real)) ∧
    Nonempty (real.obj (diagonal T) ≅ real.obj (columns T ⋙ real)) := by
  sorry

end OMA.S_mo_467372_c2
