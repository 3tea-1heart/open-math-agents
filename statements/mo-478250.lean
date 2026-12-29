import Mathlib

/-!
# Space of thick ending laminations

Source: https://mathoverflow.net/questions/478250 (Ian Agol)
Credit: @SirMacke

Source question. Let `Σ` be a closed connected oriented surface of genus `g > 1`. Is the space
`EL_thick(Σ)` of thick ending laminations path connected?  As in the source:

* `EL(Σ)` is the ideal (Gromov) boundary of the curve complex `C(Σ)` (Klarreich); this is the
  model used here, with its usual topology. Only the 1-skeleton (the curve graph) is needed, since
  its inclusion in `C(Σ)` is a quasi-isometry.
* `EL_thick(Σ)` is the set of ending laminations of the geometrically infinite thick `+` ends of
  complete hyperbolic metrics without cusps on `Σ × ℝ`. An end is thick when the injectivity
  radius is bounded below by a positive constant on it; the constant may depend on the lamination.

`main` is the positive form of this question, for every `g > 1`. The variation in the source
(one end invariant and the constant `ε` both fixed) is a different, stronger question and is not
part of this statement.

Known cases: for closed surfaces of genus at least 5, path connectivity of the set of cobounded
foliations is a theorem of Chaika and Hensel (arXiv:1909.03668, see also arXiv:2410.22518).
-/

namespace OMA.S_mo_478250

open Filter Topology
open scoped commutatorElement

/-! ### Closed oriented surfaces of genus `g` -/

/-- The product of commutators `[a₁, b₁] ⋯ [a_g, b_g]` in the free group on `a_i = (i, false)`,
`b_i = (i, true)`. -/
def surfaceRelator (g : ℕ) : FreeGroup (Fin g × Bool) :=
  (List.ofFn fun i : Fin g => ⁅FreeGroup.of (i, false), FreeGroup.of (i, true)⁆).prod

/-- The fundamental group of the closed oriented surface of genus `g`. -/
abbrev SurfaceGroup (g : ℕ) : Type := PresentedGroup {surfaceRelator g}

/-- `S` is a closed connected orientable surface of genus `g`: a compact connected Hausdorff
topological 2-manifold with the fundamental group of the oriented surface of genus `g`. By the
classification of closed surfaces the fundamental group determines the surface, and it
distinguishes orientable from non-orientable ones. -/
structure IsClosedOrientableSurface (S : Type) [TopologicalSpace S] (g : ℕ) : Prop where
  t2 : T2Space S
  compact : CompactSpace S
  connected : ConnectedSpace S
  locallyEuclidean : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2)) S)
  genus : ∀ x : S, Nonempty (FundamentalGroup S x ≃* SurfaceGroup g)

/-! ### The curve graph -/

/-- Loops in `X`, as continuous maps from the circle `ℝ / ℤ`. -/
abbrev Loop (X : Type) [TopologicalSpace X] : Type := C(UnitAddCircle, X)

/-- The loop with the opposite direction. -/
def Loop.reverse {X : Type} [TopologicalSpace X] (c : Loop X) : Loop X :=
  c.comp ⟨fun t => -t, continuous_neg⟩

/-- Essential simple closed curves: injective loops that are not homotopic to a constant. -/
def EssentialCurve (S : Type) [TopologicalSpace S] : Type :=
  {c : Loop S // Function.Injective c ∧ ¬ c.Nullhomotopic}

/-- Two curves are equivalent when they are freely homotopic up to direction. For essential simple
closed curves on a surface this is the same as being isotopic up to direction (Baer, Epstein). -/
def EssentialCurve.Rel {S : Type} [TopologicalSpace S] (a b : EssentialCurve S) : Prop :=
  a.1.Homotopic b.1 ∨ a.1.Homotopic b.1.reverse

/-- Vertices of the curve complex: isotopy classes of undirected essential simple closed curves. -/
def CurveClass (S : Type) [TopologicalSpace S] : Type :=
  Quot (EssentialCurve.Rel (S := S))

/-- The curve graph: distinct classes are adjacent when they have disjoint representatives. -/
def curveGraph (S : Type) [TopologicalSpace S] : SimpleGraph (CurveClass S) where
  Adj a b := a ≠ b ∧ ∃ c d : EssentialCurve S,
    Quot.mk _ c = a ∧ Quot.mk _ d = b ∧ Disjoint (Set.range c.1) (Set.range d.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    obtain ⟨c, d, hc, hd, hcd⟩ := h.2
    exact ⟨d, c, hd, hc, hcd.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-! ### The Gromov boundary of a graph -/

section GromovBoundary

variable {V : Type} (G : SimpleGraph V)

/-- The Gromov product `(x | y)_o` for the path metric of the graph. -/
noncomputable def gromovProduct (o x y : V) : ℝ :=
  ((G.dist o x : ℝ) + G.dist o y - G.dist x y) / 2

/-- Sequences converging to infinity: `(x_i | x_j)_o → ∞` as `i, j → ∞`. -/
def BoundarySeq : Type :=
  {x : ℕ → V // ∀ o : V,
    Tendsto (fun p : ℕ × ℕ => gromovProduct G o (x p.1) (x p.2)) atTop atTop}

/-- Two such sequences are equivalent when `(x_i | y_j)_o → ∞` as `i, j → ∞`. -/
def BoundarySeq.Rel (x y : BoundarySeq G) : Prop :=
  ∀ o : V, Tendsto (fun p : ℕ × ℕ => gromovProduct G o (x.1 p.1) (y.1 p.2)) atTop atTop

/-- The Gromov boundary. (For a hyperbolic graph `BoundarySeq.Rel` is already an equivalence
relation, so `Quot` identifies exactly the equivalent sequences.) -/
def GromovBoundary : Type := Quot (BoundarySeq.Rel G)

/-- `Near G o r ξ η`: the extended Gromov product of `ξ` and `η` is at least `r`, as witnessed by
sequences `x → ξ`, `y → η` with `(x_i | y_j)_o ≥ r` for all large `i, j`. -/
def Near (o : V) (r : ℝ) (ξ η : GromovBoundary G) : Prop :=
  ∃ x y : BoundarySeq G, Quot.mk _ x = ξ ∧ Quot.mk _ y = η ∧
    ∀ᶠ p : ℕ × ℕ in atTop, r ≤ gromovProduct G o (x.1 p.1) (y.1 p.2)

/-- The usual topology on the Gromov boundary: the sets `{η | (ξ | η)_o ≥ r}` for `r → ∞` form a
neighbourhood basis at `ξ`. -/
instance : TopologicalSpace (GromovBoundary G) where
  IsOpen U := ∀ ξ ∈ U, ∀ o : V, ∃ r : ℝ, ∀ η, Near G o r ξ η → η ∈ U
  isOpen_univ := fun _ _ _ => ⟨0, fun _ _ => trivial⟩
  isOpen_inter := by
    intro U W hU hW ξ hξ o
    obtain ⟨r, hr⟩ := hU ξ hξ.1 o
    obtain ⟨s, hs⟩ := hW ξ hξ.2 o
    refine ⟨max r s, fun η h => ?_⟩
    obtain ⟨x, y, hx, hy, h⟩ := h
    exact ⟨hr η ⟨x, y, hx, hy, h.mono fun _ hp => (le_max_left r s).trans hp⟩,
      hs η ⟨x, y, hx, hy, h.mono fun _ hp => (le_max_right r s).trans hp⟩⟩
  isOpen_sUnion := by
    intro 𝒰 h𝒰 ξ hξ o
    obtain ⟨U, hU, hξU⟩ := hξ
    obtain ⟨r, hr⟩ := h𝒰 U hU ξ hξU o
    exact ⟨r, fun η h => ⟨U, hU, hr η h⟩⟩

/-- A sequence of vertices converges to the boundary point `ξ`. -/
def ConvergesTo (x : ℕ → V) (ξ : GromovBoundary G) : Prop :=
  ∃ y : BoundarySeq G, y.1 = x ∧ Quot.mk _ y = ξ

end GromovBoundary

/-- The space `EL(S)` of ending laminations, as the Gromov boundary of the curve complex. -/
abbrev EndingLamination (S : Type) [TopologicalSpace S] : Type := GromovBoundary (curveGraph S)

/-! ### Hyperbolic 3-manifolds -/

/-- `cosh` of the hyperbolic distance between two points of the upper half-space
`{(z, t) ∈ ℂ × ℝ | t > 0}`, that is `1 + (|z - z'|² + (t - t')²) / (2 t t')`. -/
noncomputable def coshHyperbolicDist (p q : ℂ × ℝ) : ℝ :=
  1 + (‖p.1 - q.1‖ ^ 2 + (p.2 - q.2) ^ 2) / (2 * p.2 * q.2)

/-- The open ball of radius `r` about `x` is isometric to a ball of radius `r` in hyperbolic
3-space, with centre going to centre. -/
def IsHyperbolicBall {M : Type} [MetricSpace M] (x : M) (r : ℝ) : Prop :=
  ∃ f : M → ℂ × ℝ, 0 < (f x).2 ∧
    f '' Metric.ball x r = {q | 0 < q.2 ∧ coshHyperbolicDist (f x) q < Real.cosh r} ∧
    ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r,
      Real.cosh (dist y z) = coshHyperbolicDist (f y) (f z)

/-- `M` is a complete hyperbolic 3-manifold with its Riemannian distance: a complete metric space
that is locally isometric to hyperbolic 3-space and in which any two points are joined by a
shortest path. -/
structure IsCompleteHyperbolic (M : Type) [MetricSpace M] : Prop where
  complete : CompleteSpace M
  locallyHyperbolic : ∀ x : M, ∃ r > 0, IsHyperbolicBall x r
  geodesic : ∀ x y : M, ∃ c : ℝ → M, c 0 = x ∧ c (dist x y) = y ∧
    ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), dist (c s) (c t) = |s - t|

/-- A closed geodesic: a loop which locally is a shortest path of constant speed `ℓ > 0`. -/
def IsClosedGeodesic {M : Type} [MetricSpace M] (c : Loop M) : Prop :=
  ∃ ℓ > 0, ∀ t : ℝ, ∃ δ > 0, ∀ s ∈ Metric.ball t δ, ∀ s' ∈ Metric.ball t δ,
    dist (c (s : UnitAddCircle)) (c (s' : UnitAddCircle)) = ℓ * |s - s'|

/-- `M` has no cusps: every loop that is not homotopic to a constant is freely homotopic to a closed
geodesic (no nontrivial element of the fundamental group is parabolic). -/
def NoCusps (M : Type) [MetricSpace M] : Prop :=
  ∀ c : Loop M, ¬ c.Nullhomotopic → ∃ c' : Loop M, IsClosedGeodesic c' ∧ c.Homotopic c'

section Ends

variable {S : Type} [TopologicalSpace S] {M : Type} [MetricSpace M]

/-- The loop `c × {0}` in `M ≅ S × ℝ`. -/
def pushLoop (φ : S × ℝ ≃ₜ M) (c : Loop S) : Loop M :=
  ⟨fun t => φ (c t, 0), φ.continuous.comp (c.continuous.prodMk continuous_const)⟩

/-- The `+` end of `M ≅ S × ℝ` is thick: the injectivity radius is bounded below by some `ε > 0` on
some neighbourhood `S × [T, ∞)` of the end. -/
def PlusEndThick (φ : S × ℝ ≃ₜ M) : Prop :=
  ∃ ε > 0, ∃ T : ℝ, ∀ (x : S) (t : ℝ), T ≤ t → IsHyperbolicBall (φ (x, t)) ε

/-- The `+` end of `M ≅ S × ℝ` is geometrically infinite with ending lamination `ν`: there are
essential simple closed curves `α_n` on `S`, converging to `ν` in `C(S) ∪ ∂C(S)`, with geodesic
representatives in `M` that leave every compact set through the `+` end. -/
def PlusEndLamination (φ : S × ℝ ≃ₜ M) (ν : EndingLamination S) : Prop :=
  ∃ α : ℕ → EssentialCurve S, ConvergesTo (curveGraph S) (fun n => Quot.mk _ (α n)) ν ∧
    ∃ γ : ℕ → Loop M,
      (∀ n, IsClosedGeodesic (γ n) ∧ (pushLoop φ (α n).1).Homotopic (γ n)) ∧
      ∀ T : ℝ, ∀ᶠ n in atTop, ∀ t, T < (φ.symm (γ n t)).2

end Ends

/-- `EL_thick(S)`: the ending laminations of the geometrically infinite thick `+` ends of complete
hyperbolic metrics without cusps on `S × ℝ`. -/
def thickEndingLaminations (S : Type) [TopologicalSpace S] : Set (EndingLamination S) :=
  {ν | ∃ (M : Type) (_ : MetricSpace M) (φ : S × ℝ ≃ₜ M),
    IsCompleteHyperbolic M ∧ NoCusps M ∧ PlusEndThick φ ∧ PlusEndLamination φ ν}

/-- For every closed oriented surface `S` of genus `g > 1`, the space `EL_thick(S)` of thick ending
laminations, with the topology induced from `EL(S) = ∂C(S)`, is path connected. -/
theorem main : ∀ g : ℕ, 1 < g → ∀ (S : Type) [TopologicalSpace S],
    IsClosedOrientableSurface S g → IsPathConnected (thickEndingLaminations S) := by
  sorry

end OMA.S_mo_478250
