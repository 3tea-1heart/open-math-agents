import Mathlib

/-!
# $E_\infty$-maps of diagrams

Source: https://mathoverflow.net/questions/356893
Credit: @SirMacke

**Question.** Let `V` be a symmetric monoidal `∞`-category, `I` a simplicial set, `U : CAlg(V) → V`
the forgetful functor and `A, B : I → CAlg(V)` two diagrams. Given `f : UA → UB` in `V^I` and, for each
vertex `i` of `I`, a map `A_i → B_i` in `CAlg(V)` lifting `f_i`, does `f` lift, up to equivalence in
`V^I`, to a map `A → B` in `CAlg(V)^I`?  The question is asked for general `V` and `I`, and the
asker expects the answer to be no; `main` states this expected (negative) answer, so that a proof of
`main` is a counterexample and a disproof of `main` shows that lifts always exist.

**Conventions** (Lurie, *Higher Topos Theory* = HTT, *Higher Algebra* = HA).
`∞`-categories are quasicategories. A symmetric monoidal `∞`-category is a coCartesian fibration
`V^⊗ → N(Fin_*)` with the Segal property (HA 2.0.0.7), its underlying `∞`-category is the fibre over
`⟨1⟩`, and a commutative (`= E_∞`) algebra is a section sending inert maps to coCartesian edges
(HA 2.1.2.7, 2.1.3.1). `CAlg(V)` is a full subcategory of the `∞`-category of sections, so a map
`K → CAlg(V)` is a map `K × N(Fin_*) → V^⊗` over `N(Fin_*)` whose section at each vertex of `K` is an
algebra. A morphism of `CAlg(V)^I` is a map `I × Δ¹ → CAlg(V)`, and similarly for `V^I`.
The special case `V = Sp`, `I = N(Δᵒᵖ)` and the `E_1`-variant mentioned in the source are not
part of this statement.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet

namespace OMA.S_mo_356893

/-! ### The category `Fin_*` -/

/-- The object `⟨n⟩ = {0, 1, …, n}`, pointed at `0`, of the category `Fin_*`. -/
structure FinStar : Type u where
  /-- the number `n` of elements different from the base point -/
  card : ℕ

/-- Morphisms `⟨m⟩ → ⟨n⟩` are the maps preserving the base point `0`. -/
instance : Category.{0} FinStar.{u} where
  Hom m n := {f : Fin (m.card + 1) → Fin (n.card + 1) // f 0 = 0}
  id _ := ⟨fun i => i, rfl⟩
  comp f g := ⟨fun i => g.1 (f.1 i), (congrArg g.1 f.2).trans g.2⟩

/-- A map of `Fin_*` is inert if each element other than the base point has exactly one preimage. -/
def FinStar.Inert {m n : FinStar.{u}} (f : m ⟶ n) : Prop :=
  ∀ j : Fin (n.card + 1), j ≠ 0 → ∃! i : Fin (m.card + 1), f.1 i = j

/-- The map `ρ^i : ⟨n⟩ → ⟨1⟩` sending the `i`-th non-base element to `1` and all others to `0`. -/
def FinStar.rho (n : ℕ) (i : Fin n) : (⟨n⟩ : FinStar.{u}) ⟶ ⟨1⟩ :=
  ⟨fun j => if j = i.succ then 1 else 0, if_neg (Fin.succ_ne_zero i).symm⟩

/-- The nerve `N(Fin_*)`. -/
abbrev NFin : SSet.{u} := nerve FinStar.{u}

/-- The vertex `⟨n⟩` of `N(Fin_*)`. -/
def NFin.vertex (n : ℕ) : NFin.{u} _⦋0⦌ := ComposableArrows.mk₀ ⟨n⟩

/-! ### Simplicial sets -/

/-- The vertices `0` and `1` of `Δ¹`. -/
def pt (a : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm a

/-- The inclusion `X ≅ X × {v} → X × K` of the slice at a vertex `v` of `K`. -/
def slice (X : SSet.{u}) {K : SSet.{u}} (v : K _⦋0⦌) : X ⟶ X ⊗ K :=
  lift (𝟙 X) (SSet.const v)

/-- An edge `e` of `X` is `p`-coCartesian if every map `Λ^n_0 → X`, `n ≥ 2`, whose edge `0 → 1` is `e`
extends to `Δ^n` compatibly with a given `Δ^n → S` (dual of HTT 2.4.1.4). -/
def IsCocartesianEdge {X S : SSet.{u}} (p : X ⟶ S) (e : X _⦋1⦌) : Prop :=
  ∀ (n : ℕ) (σ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X) (τ : Δ[n + 2] ⟶ S),
    σ ≫ p = Λ[n + 2, 0].ι ≫ τ →
    σ.app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
      refine (Finset.card_le_two (a := 0) (b := 1)).trans' ?_ |>.trans (by omega)
      simp)) = e →
    ∃ τ' : Δ[n + 2] ⟶ X, Λ[n + 2, 0].ι ≫ τ' = σ ∧ τ' ≫ p = τ

/-- CoCartesian fibrations (dual of HTT 2.4.2.1). -/
def IsCocartesianFibration {X S : SSet.{u}} (p : X ⟶ S) : Prop :=
  InnerFibration p ∧
    ∀ (x : X _⦋0⦌) (e : S _⦋1⦌), S.δ 1 e = p.app _ x →
      ∃ e' : X _⦋1⦌, X.δ 1 e' = x ∧ p.app _ e' = e ∧ IsCocartesianEdge p e'

/-- The fibre of `p : X → S` over a vertex `s` of `S`. -/
def fibre {X S : SSet.{u}} (p : X ⟶ S) (s : S _⦋0⦌) : X.Subcomplex where
  obj m := {x | p.app m x = (SSet.const s : X ⟶ S).app m x}
  map {m m'} g x hx := by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
    rw [NatTrans.naturality_apply, hx, ← NatTrans.naturality_apply]

/-- Equivalences of `∞`-categories: maps with an inverse up to homotopies parametrized by the
nerve `J` of the walking isomorphism. -/
def IsCategoricalEquivalence {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∃ (g : Y ⟶ X) (H : X ⊗ coherentIso.{u} ⟶ X) (K : Y ⊗ coherentIso.{u} ⟶ Y),
    slice X coherentIso.x₀ ≫ H = f ≫ g ∧ slice X coherentIso.x₁ ≫ H = 𝟙 X ∧
    slice Y coherentIso.x₀ ≫ K = g ≫ f ∧ slice Y coherentIso.x₁ ≫ K = 𝟙 Y

/-! ### Symmetric monoidal `∞`-categories and their algebras -/

/-- `R : X_s → X_t` is the functor induced by the edge `e : s → t` of the base of a coCartesian
fibration `p : X → S`: there is a map `X_s × Δ¹ → X` over `e` from the inclusion of `X_s` to `R` all
of whose edges `{x} × Δ¹` are `p`-coCartesian. -/
def IsInducedFunctor {X S : SSet.{u}} (p : X ⟶ S) {s t : S _⦋0⦌} (e : S _⦋1⦌)
    (R : (fibre p s : SSet.{u}) ⟶ (fibre p t : SSet.{u})) : Prop :=
  ∃ H : (fibre p s : SSet.{u}) ⊗ Δ[1] ⟶ X,
    H ≫ p = snd _ _ ≫ yonedaEquiv.symm e ∧
    slice _ (pt 0) ≫ H = (fibre p s).ι ∧
    slice _ (pt 1) ≫ H = R ≫ (fibre p t).ι ∧
    ∀ x : (fibre p s : SSet.{u}) _⦋0⦌,
      IsCocartesianEdge p (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H))

/-- A (small) symmetric monoidal `∞`-category (HA 2.0.0.7). -/
structure SymMonInfCat : Type (u + 1) where
  /-- the total space `V^⊗` -/
  tensor : SSet.{u}
  /-- the projection `V^⊗ → N(Fin_*)` -/
  p : tensor ⟶ NFin.{u}
  cocartesian : IsCocartesianFibration p
  /-- the functors induced by the `ρ^i` exhibit `V^⊗_⟨n⟩` as the `n`-th power of `V^⊗_⟨1⟩` -/
  segal : ∀ n : ℕ, ∃ R : Fin n → ((fibre p (NFin.vertex n) : SSet.{u}) ⟶
      (fibre p (NFin.vertex 1) : SSet.{u})),
    (∀ i, IsInducedFunctor p (ComposableArrows.mk₁ (FinStar.rho n i)) (R i)) ∧
    IsCategoricalEquivalence (Limits.Pi.lift R)

namespace SymMonInfCat

variable (V : SymMonInfCat.{u})

/-- The underlying `∞`-category of `V`. -/
abbrev underlying : SSet.{u} := (fibre V.p (NFin.vertex 1) : SSet.{u})

/-- Maps of simplicial sets `K → CAlg(V)`. -/
structure AlgDiagram (K : SSet.{u}) where
  /-- the corresponding map `K × N(Fin_*) → V^⊗` -/
  map : K ⊗ NFin.{u} ⟶ V.tensor
  map_p : map ≫ V.p = snd _ _
  inert : ∀ (k : K _⦋0⦌) {m n : FinStar.{u}} (f : m ⟶ n), FinStar.Inert f →
    IsCocartesianEdge V.p
      ((lift (SSet.const k) (𝟙 NFin.{u}) ≫ map).app _ (ComposableArrows.mk₁ f))

variable {V}

/-- Restriction of a diagram `K → CAlg(V)` along `g : L → K`. -/
def AlgDiagram.restrict {K L : SSet.{u}} (A : V.AlgDiagram K) (g : L ⟶ K) : V.AlgDiagram L where
  map := (g ▷ NFin.{u}) ≫ A.map
  map_p := by simp [A.map_p]
  inert k m n f hf := by
    have h := A.inert (g.app _ k) f hf
    have e : lift (SSet.const k) (𝟙 NFin.{u}) ≫ g ▷ NFin.{u} =
        lift (SSet.const (g.app _ k)) (𝟙 NFin.{u}) := by
      ext1 <;> simp
    rwa [← Category.assoc, e]

/-- The composite of `K → CAlg(V)` with the forgetful functor `U : CAlg(V) → V`, which evaluates an
algebra at `⟨1⟩`. -/
def AlgDiagram.forget {K : SSet.{u}} (A : V.AlgDiagram K) : K ⟶ V.underlying :=
  Subcomplex.lift (slice K (NFin.vertex 1) ≫ A.map) (by
    rintro m _ ⟨x, rfl⟩
    have h : (slice K (NFin.vertex 1) ≫ A.map) ≫ V.p = SSet.const (NFin.vertex 1) := by
      rw [Category.assoc, A.map_p]; simp [slice]
    exact congrArg (fun φ => φ.app m x) h)

/-- Two maps `f, g : I × Δ¹ → X`, seen as edges of `X^I` with the same end points, are homotopic:
there is a `2`-simplex of `X^I` with faces `d₂ = f`, `d₁ = g` and `d₀` degenerate. For an
`∞`-category `X` this is the equality of `f` and `g` in the homotopy category of `X^I`. -/
def EdgeHomotopic {I X : SSet.{u}} (f g : I ⊗ Δ[1] ⟶ X) : Prop :=
  ∃ h : I ⊗ Δ[2] ⟶ X,
    I ◁ stdSimplex.δ 2 ≫ h = f ∧ I ◁ stdSimplex.δ 1 ≫ h = g ∧
    I ◁ stdSimplex.δ 0 ≫ h = fst _ _ ≫ slice I (pt 1) ≫ g

/-- `f : UA → UB` lifts at the vertex `i` to a map of algebras `A_i → B_i`. -/
def LiftsAt {I : SSet.{u}} (A B : V.AlgDiagram I) (f : I ⊗ Δ[1] ⟶ V.underlying) (i : I _⦋0⦌) :
    Prop :=
  ∃ t : V.AlgDiagram Δ[1],
    t.restrict (SSet.const (pt 0) : Δ[0] ⟶ Δ[1]) = A.restrict (SSet.const i) ∧
    t.restrict (SSet.const (pt 1) : Δ[0] ⟶ Δ[1]) = B.restrict (SSet.const i) ∧
    t.forget = lift (SSet.const i) (𝟙 Δ[1]) ≫ f

/-- `f : UA → UB` lifts, up to equivalence in `V^I`, to a map `A → B` in `CAlg(V)^I`. -/
def Lifts {I : SSet.{u}} (A B : V.AlgDiagram I) (f : I ⊗ Δ[1] ⟶ V.underlying) : Prop :=
  ∃ F : V.AlgDiagram (I ⊗ Δ[1]),
    F.restrict (slice I (pt 0)) = A ∧ F.restrict (slice I (pt 1)) = B ∧
    EdgeHomotopic F.forget f

end SymMonInfCat

/-- It is not true that a map `f : UA → UB` of underlying diagrams which lifts at each vertex of `I`
to a map of `E_∞`-algebras always lifts to a map of diagrams of `E_∞`-algebras. -/
theorem main : ¬ ∀ (V : SymMonInfCat.{u}) (I : SSet.{u}) (A B : V.AlgDiagram I)
    (f : I ⊗ Δ[1] ⟶ V.underlying),
    slice I (pt 0) ≫ f = A.forget → slice I (pt 1) ≫ f = B.forget →
    (∀ i : I _⦋0⦌, SymMonInfCat.LiftsAt A B f i) → SymMonInfCat.Lifts A B f := by
  sorry

end OMA.S_mo_356893
