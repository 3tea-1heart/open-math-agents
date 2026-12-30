import OMAReductions.R_mo_483679_R1
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Nested reduction for step H1 of `mo-483679.R1`

Step H1 of `mo-483679.R1` says: on a closed 3-manifold every negatively curved metric is joined,
through negatively curved metrics, to metrics of bounded volume whose curvature is as close to `-1`
as we like in the integral `L^q` sense, for some `q > 3/2`. Here it is split into three known
theorems on the Ricci flow and one new step.

## The steps

* H1 (KNOWN). Existence and continuation. On a closed manifold the Ricci flow with a given smooth
  initial metric exists for all times `t ≥ 0`, or it exists on `[0, T)` and the maximum of the
  curvature tends to infinity as `t → T`.
  R. S. Hamilton, Three-manifolds with positive Ricci curvature, J. Differential Geom. 17 (1982),
  255-306, Theorems 4.2 and 14.1. See also P. Topping, Lectures on the Ricci flow, LMS Lecture
  Note Series 325 (2006), Theorems 5.2.1 and 5.3.1.
* H2 (KNOWN). Derivative estimates. If the curvature of a Ricci flow on a closed manifold is at
  most `K` on `[a, b]` and `K (b - a) ≤ A`, then the `m`-th derivatives of the curvature at the
  time `t` are at most `C K (t - a)^(-m/2)`, where `C` depends only on `m`, `A` and the dimension.
  W.-X. Shi, Deforming the metric on complete Riemannian manifolds, J. Differential Geom. 30
  (1989), 223-301. In this form: B. Chow and D. Knopf, The Ricci Flow: An Introduction (2004),
  Theorem 7.1. See also Topping, Theorem 3.3.1, for `K (b - a) ≤ 1`.
* H3 (KNOWN). Compactness. Ricci flows on closed connected manifolds, given on an open interval,
  with curvature bounded on compact sets of times, and with injectivity radius bounded below and
  diameter bounded above at one time, have a subsequence that converges smoothly, after
  diffeomorphisms, to a Ricci flow on a closed manifold.
  R. S. Hamilton, A compactness property for solutions of the Ricci flow, Amer. J. Math. 117
  (1995), 545-572, Main Theorem. See also B. Kleiner and J. Lott, Notes on Perelman's papers,
  Geom. Topol. 12 (2008), Corollary E.4. The bound on the diameter makes the limit closed.
* H4 (NEW). For an exponent `q > 3/2` and every negatively curved metric `g` on a closed
  3-manifold there is a sequence of metrics in the chain component of `g` such that
  (a) every Ricci flow that starts from them satisfies uniform bounds on the curvature, the
  injectivity radius and the diameter up to a common time `τ`, and
  (b) every smooth limit of these flows on `(0, τ)` that satisfies the estimates of H2 leads to a
  metric with all the properties required in step H1 of `mo-483679.R1`.

STATUS OF H4. The new step is proved only on paper. The sequence minimises a curvature functional,
and (b) rests on a one-sided Euler-Lagrange inequality for the limit flow. The current version of
the paper proof has had one independent check, which found no errors. No part of it is formalised,
and it is not published. The theorems of Hamilton and Shi enter only through H1, H2 and H3. Three
other known theorems are used inside H4:
an isoperimetric inequality in simply connected 3-manifolds of nonpositive curvature (Hoffman and
Spruck 1974, Kleiner 1992), a theorem on lower semicontinuity of integral functionals (Ioffe 1977),
and the fact that the invariant distance on positive definite matrices is a length distance
(Bhatia, Positive Definite Matrices, 2007, Theorem 6.1.6). The paper proof also uses standard facts
(the Cartan-Hadamard theorem, comparison theorems, Sobolev and Poincare inequalities) and a computer
certificate in exact rational arithmetic: the positivity of explicit matrices of size at most 4 x 4.

## Conventions shared by the steps

* `P a φ` is the pullback of the metric `a` under `φ : E → M`, a function on `E` whose values are
  bilinear forms.
* `N a φ` says that `φ` is smooth and `(φ^* a)_u (u, v) = ⟪u, v⟫` for `u` near `0`. By the Gauss
  lemma this holds exactly when `φ`, near `0`, is the exponential map of `a` at the point `φ 0`
  composed with a linear isometry. So `φ` gives normal coordinates centred at `φ 0`.
* At the centre of normal coordinates the first derivatives of the metric vanish, the second
  derivatives and the curvature tensor determine each other linearly, and `3 Δ (φ^* a) = -2 Ric`.
  So `F G I` says that `G` is a smooth solution of the Ricci flow `∂G/∂t = -2 Ric` for `t ∈ I`.
* `R m a K` says that at the centre of all normal coordinates the derivatives of order `m` of the
  metric `a` are at most `K`. For `m = 2` this is a bound on the curvature. For `m = j + 2` it is,
  up to products of lower derivatives, a bound on the `j`-th covariant derivative of the curvature.
* On a closed connected manifold, midpoints of all pairs of points at distance less than `ι` are
  unique exactly when the injectivity radius is at least `ι`.

The steps H1, H2 and H3 are stated for every finite dimension. The theorem `main` is proved in
full: H4 (a) and H1 give flows on `[0, τ)`, H3 gives a limit flow on `(0, τ)`, H2 gives its
derivative estimates, and H4 (b) concludes.
-/

open Bundle (ContMDiffRiemannianMetric RiemannianBundle)
open Manifold Set Filter Topology
open Relation (ReflTransGen)
open Real (cosh)
open scoped ContDiff Laplacian
open OMA.S_mo_483679

namespace OMA.R_mo_483679_R1_H1_R1

def H1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
    let X := ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
    let P (a : X) (φ : E → M) (u : E) : E →L[ℝ] E →L[ℝ] ℝ :=
      let d : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ u
      (show E →L[ℝ] E →L[ℝ] ℝ from a.inner (φ u)).bilinearComp d d
    let N (a : X) (φ : E → M) := ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ ∧
      ∀ᶠ u in 𝓝 0, ∀ v, P a φ u u v = inner ℝ u v
    let R (m : ℕ) (a : X) (K : ℝ) := ∀ φ, N a φ → ‖iteratedFDeriv ℝ m (P a φ) 0‖ ≤ K
    let F (G : ℝ → X) (I : Set ℝ) := ∀ t ∈ I, ∀ φ, N (G t) φ →
      ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ P (G z.1) φ z.2) (I ×ˢ univ) ∧
      HasDerivWithinAt (fun s ↦ P (G s) φ 0) ((3 : ℝ) • Δ (P (G t) φ) 0) I t
    ∀ g : X, ∃ (G : ℝ → X) (I : Set ℝ), G 0 = g ∧ F G I ∧
      (I = Ici 0 ∨ ∃ T > 0, I = Ico 0 T ∧ ∀ K, ∃ t₀ < T, ∀ t ∈ Ioo t₀ T, ¬ R 2 (G t) K)
def H2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (m : ℕ) (A : ℝ), ∃ C : ℝ,
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
    let X := ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
    let P (a : X) (φ : E → M) (u : E) : E →L[ℝ] E →L[ℝ] ℝ :=
      let d : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ u
      (show E →L[ℝ] E →L[ℝ] ℝ from a.inner (φ u)).bilinearComp d d
    let N (a : X) (φ : E → M) := ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ ∧
      ∀ᶠ u in 𝓝 0, ∀ v, P a φ u u v = inner ℝ u v
    let R (m : ℕ) (a : X) (K : ℝ) := ∀ φ, N a φ → ‖iteratedFDeriv ℝ m (P a φ) 0‖ ≤ K
    let F (G : ℝ → X) (I : Set ℝ) := ∀ t ∈ I, ∀ φ, N (G t) φ →
      ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ P (G z.1) φ z.2) (I ×ˢ univ) ∧
      HasDerivWithinAt (fun s ↦ P (G s) φ 0) ((3 : ℝ) • Δ (P (G t) φ) 0) I t
    ∀ (G : ℝ → X) (a b K : ℝ), a < b → K * (b - a) ≤ A → F G (Icc a b) →
      (∀ t ∈ Icc a b, R 2 (G t) K) →
      ∀ t ∈ Ioc a b, R (m + 2) (G t) (C * K / (t - a) ^ (m / 2 : ℝ))
def H3 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (M : ℕ → Type) [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)]
    [∀ i, SecondCountableTopology (M i)] [∀ i, CompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)],
    let X i := ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M i ↦ TangentSpace 𝓘(ℝ, E) x)
    let P i (a : X i) (φ : E → M i) (u : E) : E →L[ℝ] E →L[ℝ] ℝ :=
      let d : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ u
      (show E →L[ℝ] E →L[ℝ] ℝ from a.inner (φ u)).bilinearComp d d
    let N i (a : X i) (φ : E → M i) := ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ ∧
      ∀ᶠ u in 𝓝 0, ∀ v, P i a φ u u v = inner ℝ u v
    let F i (G : ℝ → X i) (I : Set ℝ) := ∀ t ∈ I, ∀ φ, N i (G t) φ →
      ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ P i (G z.1) φ z.2) (I ×ˢ univ) ∧
      HasDerivWithinAt (fun s ↦ P i (G s) φ 0) ((3 : ℝ) • Δ (P i (G t) φ) 0) I t
    ∀ (I : Set ℝ) (t₀ ι D : ℝ) (G : ∀ i, ℝ → X i),
      IsOpen I → I.OrdConnected → t₀ ∈ I → 0 < ι → (∀ i, F i (G i) I) →
      (∀ J ⊆ I, IsCompact J → ∃ K, ∀ i, ∀ t ∈ J, ∀ φ, N i (G i t) φ →
        ‖iteratedFDeriv ℝ 2 (P i (G i t) φ) 0‖ ≤ K) →
      (∀ i, let d (x y : M i) : ℝ :=
          letI : RiemannianBundle (fun p : M i ↦ TangentSpace 𝓘(ℝ, E) p) :=
            ⟨(G i t₀).toRiemannianMetric⟩; open Bundle in (riemannianEDist 𝓘(ℝ, E) x y).toReal
        ∀ x y, d x y ≤ D ∧ (d x y < ι → ∃! m, d x m = d x y / 2 ∧ d y m = d x y / 2)) →
      ∃ (k : ℕ → ℕ) (H : ℝ → X (k 0)) (ψ : ∀ i, M (k 0) ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M (k i)),
        StrictMono k ∧ F (k 0) H I ∧ ∀ φ : E → M (k 0), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ →
        ∀ m, TendstoLocallyUniformlyOn
          (fun i (z : ℝ × E) ↦ iteratedFDeriv ℝ m (P (k i) (G (k i) z.1) (ψ i ∘ φ)) z.2)
          (fun z ↦ iteratedFDeriv ℝ m (P (k 0) (H z.1) φ) z.2) atTop (I ×ˢ univ)
def H4 : Prop :=
 ∃ q > (3 / 2 : ℝ), ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
 [CompactSpace M] [ConnectedSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
 (g : NegativeMetric (M := M)), ∃ V : ℝ, ∀ δ > 0,
 let X := SmoothMetric (M := M)
 let P (a : X) (φ : E → M) (u : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  let d : E →L[ℝ] E := mfderiv (𝓡 3) (𝓡 3) φ u
  .bilinearComp (a.inner (φ u)) d d
 let N a φ := ContMDiff (𝓡 3) (𝓡 3) ∞ φ ∧ ∀ᶠ u in 𝓝 0, ∀ v, P a φ u u v = inner ℝ u v
 let R m a K := ∀ φ, N a φ → ‖iteratedFDeriv ℝ m (P a φ) 0‖ ≤ K
 let F (G : ℝ → X) I := ∀ t ∈ I, ∀ φ, N (G t) φ →
  ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ P (G z.1) φ z.2) (I ×ˢ univ) ∧
  HasDerivWithinAt (fun s ↦ P (G s) φ 0) ((3 : ℝ) • Δ (P (G t) φ) 0) I t
 let J := {h // ReflTransGen negativeSegment g h}
 ∃ τ > 0, ∃ h : ℕ → J, ∀ G : ℕ → ℝ → X, (∀ i, G i 0 = (h i).1.1) →
 (∀ i, ∀ T ≤ τ, F (G i) (Ico 0 T) → ∀ t ∈ Ioo 0 T, R 2 (G i t) (1 / (τ * t)) ∧
  let d := riemannianDistance (G i t)
  ∀ x y, d x y ≤ 1 / τ ∧ (d x y < τ → ∃! m, d x m = d x y / 2 ∧ d y m = d x y / 2)) ∧
 ((∀ i, F (G i) (Ico 0 τ)) → ∀ (k : ℕ → ℕ) H (ψ : ℕ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M), StrictMono k →
 F H (Ioo 0 τ) → (∀ t ∈ Ioo 0 τ, ∀ φ, N (H t) φ → ∀ m, TendstoLocallyUniformly
  (fun i ↦ iteratedFDeriv ℝ m (P (G (k i) t) (ψ i ∘ φ))) (iteratedFDeriv ℝ m (P (H t) φ)) atTop) →
 (∀ m : ℕ, ∃ c, ∀ t ∈ Ioo 0 τ, ∀ K, K * t ≤ 1 → (∀ s ∈ Icc (t / 2) t, R 2 (H s) K) →
  R (m + 2) (H t) (c * K / t ^ (m / 2 : ℝ))) →
 ∃ h : J, let d := riemannianDistance h.1.1
 ∃ κ l : M → ℝ, ∃ r > 0, (∀ p, 0 < κ p ∧ κ p ≤ l p ∧ ∀ x y, d p x < r → d p y < r →
  ∃ m, d x m = d x y / 2 ∧ d y m = d x y / 2 ∧ ∀ z, d p z < r →
  let f k := cosh (k * d z x) + cosh (k * d z y) - 2 * cosh (k * (d x y / 2)) * cosh (k * d z m)
  0 ≤ f (κ p) ∧ f (l p) ≤ 0) ∧
 ∀ (s : Finset M) (ρ : M → ℝ), (∀ x ∈ s, 0 < ρ x ∧ ρ x < r) →
  (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ρ x + ρ y ≤ d x y) → ∑ x ∈ s, ρ x ^ 3 ≤ V ∧
  ∑ x ∈ s, ρ x ^ 3 * (|l x ^ 4 / κ x ^ 2 - 1| + |κ x ^ 2 - 1|) ^ q ≤ δ)
/-- A derivative within a set of times is also a derivative within every smaller set. The lemma is
stated for topological vector spaces, as is the definition of `HasDerivWithinAt`. -/
theorem deriv_mono {F : Type} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [ContinuousSMul ℝ F] {c : ℝ → F} {c' : F} {I J : Set ℝ} {t : ℝ} (hJI : J ⊆ I)
    (h : HasDerivWithinAt c c' I t) : HasDerivWithinAt c c' J t :=
  ⟨h.isLittleOTVS.mono (Filter.prod_mono (nhdsWithin_mono t hJI) le_rfl)⟩
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_483679_R1.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨q, hq, h4⟩ := h4
  refine ⟨q, hq, ?_⟩
  intro M _ _ _ _ _ _ _ g
  obtain ⟨V, h4⟩ := h4 M g
  refine ⟨V, fun δ hδ ↦ ?_⟩
  obtain ⟨τ, hτ, h, h4⟩ := h4 δ hδ
  -- Step 1 gives the maximal flow of every initial metric.
  choose G I hG0 hF hI using fun i ↦ h1 (EuclideanSpace ℝ (Fin 3)) M (h i).1.1
  obtain ⟨hA, hB⟩ := h4 G hG0
  -- The a priori bounds exclude a blow-up before the time `τ`.
  have hsub : ∀ i, Ico 0 τ ⊆ I i := by
    intro i
    rcases hI i with hI | ⟨T, hT, hI, hblow⟩
    · rw [hI]
      exact fun t ht ↦ ht.1
    · rw [hI]
      refine Ico_subset_Ico_right (le_of_not_gt fun hlt ↦ ?_)
      obtain ⟨t₀, ht₀, hbad⟩ := hblow (1 / (τ * (T / 2)))
      have hmax : max t₀ (T / 2) < T := max_lt ht₀ (half_lt_self hT)
      obtain ⟨t, ht, htT⟩ := exists_between hmax
      have ht1 : t₀ < t := lt_of_le_of_lt (le_max_left _ _) ht
      have ht2 : T / 2 < t := lt_of_le_of_lt (le_max_right _ _) ht
      have hT2 : 0 < T / 2 := half_pos hT
      have hFT := hF i
      rw [hI] at hFT
      refine hbad t ⟨ht1, htT⟩ fun φ hφ ↦
        ((hA i T hlt.le hFT t ⟨hT2.trans ht2, htT⟩).1 φ hφ).trans ?_
      exact one_div_le_one_div_of_le (mul_pos hτ hT2) (mul_le_mul_of_nonneg_left ht2.le hτ.le)
  have hFτ := fun i t (ht : t ∈ Ico 0 τ) φ hφ ↦
    And.intro ((hF i t (hsub i ht) φ hφ).1.mono (prod_mono (hsub i) subset_rfl))
      (deriv_mono (hsub i) (hF i t (hsub i ht) φ hφ).2)
  have hbound := fun i ↦ hA i τ le_rfl (hFτ i)
  have hIoo : Ioo 0 τ ⊆ Ico 0 τ := Ioo_subset_Ico_self
  -- Step 3 gives a limit flow on the open interval.
  obtain ⟨k, H, ψ, hk, hH, hconv⟩ := h3 (EuclideanSpace ℝ (Fin 3)) (fun _ ↦ M) (Ioo 0 τ) (τ / 2)
    τ (1 / τ) G isOpen_Ioo ordConnected_Ioo ⟨half_pos hτ, half_lt_self hτ⟩ hτ
    (fun i t ht φ hφ ↦ ⟨(hFτ i t (hIoo ht) φ hφ).1.mono (prod_mono hIoo subset_rfl),
      deriv_mono hIoo (hFτ i t (hIoo ht) φ hφ).2⟩)
    (by
      intro J hJ hJc
      rcases J.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, fun i t ht ↦ ht.elim⟩
      · obtain ⟨a, haJ, ha⟩ := hJc.exists_isLeast hne
        refine ⟨1 / (τ * a), fun i t ht φ hφ ↦ ((hbound i t (hJ ht)).1 φ hφ).trans ?_⟩
        exact one_div_le_one_div_of_le (mul_pos hτ (hJ haJ).1)
          (mul_le_mul_of_nonneg_left (ha ht) hτ.le))
    (fun i ↦ (hbound i (τ / 2) ⟨half_pos hτ, half_lt_self hτ⟩).2)
  -- Step 2 gives the derivative estimates of the limit flow, and the last step concludes.
  obtain ⟨h', κ, l, r, hr, hcomp, hpack⟩ := hB hFτ k H ψ hk hH
    (by
      intro t ht φ hφ m
      have := (hconv φ hφ.1 m).comp (fun u ↦ (t, u)) (t := univ) (fun u _ ↦ ⟨ht, mem_univ u⟩)
        (Continuous.continuousOn (by fun_prop))
      exact tendstoLocallyUniformlyOn_univ.1 this)
    (by
      intro m
      obtain ⟨C, hC⟩ := h2 (EuclideanSpace ℝ (Fin 3)) m 1
      refine ⟨C * 2 ^ (m / 2 : ℝ), fun t ht K hK hs φ hφ ↦ ?_⟩
      have ht2 : 0 < t / 2 := half_pos ht.1
      have hsub' : Icc (t / 2) t ⊆ Ioo 0 τ := fun s hs ↦ ⟨ht2.trans_le hs.1, hs.2.trans_lt ht.2⟩
      refine (hC M H (t / 2) t K (half_lt_self ht.1) (by nlinarith)
        (fun s hs φ hφ ↦ ⟨(hH s (hsub' hs) φ hφ).1.mono (prod_mono hsub' subset_rfl),
          deriv_mono hsub' (hH s (hsub' hs) φ hφ).2⟩) hs t
        ⟨half_lt_self ht.1, le_rfl⟩ φ hφ).trans (le_of_eq ?_)
      rw [sub_half, Real.div_rpow ht.1.le zero_le_two]
      field_simp)
  refine ⟨h'.1, h'.2, κ, l, fun p ↦ ⟨(hcomp p).1, (hcomp p).2.1, r, hr, fun x y hx hy ↦ ?_⟩,
    r, hr, hpack⟩
  obtain ⟨m, hxm, hym, hm⟩ := (hcomp p).2.2 x y hx hy
  exact ⟨m, hxm, hym, fun z hz ↦ ⟨sub_nonneg.1 (hm z hz).1, sub_nonpos.1 (hm z hz).2⟩⟩
end OMA.R_mo_483679_R1_H1_R1
