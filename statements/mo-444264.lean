import Mathlib

/-!
# Reconciling two notions of equivariant isotopy

Source: https://mathoverflow.net/questions/444264 (Ben Williams)
Credit: @SirMacke

Let `M` be a `G`-manifold.

* `IsGIsotopy` (first definition of the source, e.g. K. Abe 1978): `N` is a `G`-manifold and
  `H : N × [0,1] → M` is a smooth map such that every `H_t` is a `G`-equivariant embedding.
* `IsEquivariantIsotopy` (second definition, in the spirit of Freedman-Luo 1995): `N` is a
  `G`-invariant submanifold of `M` and `H : N × [0,1] → M` is an isotopy such that the image of
  every `H_t` is `G`-invariant. The induced action on `N` may vary with `t`.

A `G`-isotopy is always an equivariant isotopy. The source shows that the converse fails for
`G = ℤ`, even if one only looks at images: there is an equivariant isotopy `H` such that no
`G`-isotopy from `H_0` even has the same image as `H_1`. It asks whether the two notions become
equivalent when `G` is compact (for example finite).

`main` states this: if `G` is a compact Lie group (finite groups are the zero-dimensional case) and
`H` is an equivariant isotopy, where `N` carries the action induced from `M` through `H_0`, then
there is a `G`-isotopy `H'` from `H_0` such that `H'_1` and `H_1` have the same image.
This is the form of the comparison proved for finite cyclic and dihedral groups and a circle in `S³` in
"Types of symmetries of knots", arXiv:2306.04812, Proposition 4.3.
Manifolds are smooth, finite-dimensional, Hausdorff, second countable and without boundary. As in the
source, neither `N` nor `M` is assumed to be compact.
-/

namespace OMA.S_mo_444264

open Set Manifold
open scoped Manifold ContDiff

section Definitions

variable {EN HN EM HM : Type}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  (I : ModelWithCorners ℝ EN HN) (J : ModelWithCorners ℝ EM HM)
  {N M : Type} [TopologicalSpace N] [ChartedSpace HN N] [TopologicalSpace M] [ChartedSpace HM M]

/-- A smooth isotopy: a smooth map `H : N × [0,1] → M` such that every `H_t` is a smooth embedding. -/
structure IsIsotopy (H : N × Icc (0 : ℝ) 1 → M) : Prop where
  smooth : ContMDiff (I.prod (𝓡∂ 1)) J ∞ H
  embedding : ∀ t, IsSmoothEmbedding I J ∞ (fun x => H (x, t))

/-- First notion: an isotopy through `G`-equivariant embeddings, for a fixed action on `N`. -/
structure IsGIsotopy (G : Type) [Group G] [MulAction G N] [MulAction G M]
    (H : N × Icc (0 : ℝ) 1 → M) : Prop extends IsIsotopy I J H where
  equivariant : ∀ (t : Icc (0 : ℝ) 1) (g : G) (x : N), H (g • x, t) = g • H (x, t)

/-- Second notion: an isotopy such that the image of every `H_t` is a `G`-invariant subset. -/
structure IsEquivariantIsotopy (G : Type) [Group G] [MulAction G M]
    (H : N × Icc (0 : ℝ) 1 → M) : Prop extends IsIsotopy I J H where
  invariant : ∀ (t : Icc (0 : ℝ) 1) (g : G),
    (fun m : M => g • m) '' range (fun x => H (x, t)) = range (fun x => H (x, t))

end Definitions

theorem main :
    ∀ (EG HG : Type) [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
      [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
      (G : Type) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
      [T2Space G] [CompactSpace G]
      (EM HM : Type) [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
      [TopologicalSpace HM] (J : ModelWithCorners ℝ EM HM) [J.Boundaryless]
      (M : Type) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M]
      [T2Space M] [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul IG J ∞ G M]
      (EN HN : Type) [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
      [TopologicalSpace HN] (I : ModelWithCorners ℝ EN HN) [I.Boundaryless]
      (N : Type) [TopologicalSpace N] [ChartedSpace HN N] [IsManifold I ∞ N]
      [T2Space N] [SecondCountableTopology N] [MulAction G N] [ContMDiffSMul IG I ∞ G N]
      (H : N × Icc (0 : ℝ) 1 → M),
      IsEquivariantIsotopy I J G H →
      (∀ (g : G) (x : N), H (g • x, 0) = g • H (x, 0)) →
      ∃ H' : N × Icc (0 : ℝ) 1 → M, IsGIsotopy I J G H' ∧
        (∀ x, H' (x, 0) = H (x, 0)) ∧
        range (fun x => H' (x, 1)) = range (fun x => H (x, 1)) := by
  sorry

end OMA.S_mo_444264
