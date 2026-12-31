-- corrects: mo-128611
import Mathlib

/-!
# Decompositions of representations of pro-p groups

Source: https://mathoverflow.net/questions/128611
Credit: @yhay81

Let `P` be a pro-p group with a filtration `P = P_0 ⊇ P_1 ⊇ P_2 ⊇ ...` by normal subgroups, and let
`V` be an l-adic representation of `P`, where `l` is a prime different from `p`. The source asks
whether `V` is a direct sum of `P`-submodules `V_i`, `i ≥ 0`, such that for every `r` the
`P_r`-fixed part of `V` is the direct sum of the `V_i` with `i ≤ r`. The theorem says yes.

What is corrected: the former edition allowed arbitrary normal subgroups `P_i`, so that their
intersection could act nontrivially on `V`. Then the fixed parts do not exhaust `V` and no such
decomposition exists. Here the filtration is a filtration in the usual sense for profinite groups:
the `P_i` are closed and their intersection is trivial. The source does not spell out these two
conditions.

Conventions.
* Pro-p group: a compact, Hausdorff, totally disconnected topological group all of whose quotients
  by open normal subgroups are p-groups.
* l-adic representation: a finite-dimensional vector space over `ℚ_[l]` with its Hausdorff vector
  space topology and a continuous linear action of `P`.
* The source writes `V^{P_i}` in the displayed formula; the text before it speaks of the
  `P_r`-fixed part, so `V^{P_r}` is meant.
* The source writes `P_{i+1} < P_i`. Only `P_{i+1} ≤ P_i` is assumed here, which includes the strict
  case and also allows finite groups `P`.

In the comments Marc Palm takes, for complex representations, the orthogonal complement of
`V^{P_{i-1}}` in `V^{P_i}` as `V_i` and suggests to copy this to the l-adic case, and Will Sawin
states that the l-adic representations of pro-p groups are semisimple if `l ≠ p`. The proof takes
invariant complements in the same way. The asker's request for a reference, made in a comment, is
not treated.
-/

namespace OMA.S_mo_128611_c2

/-- Every quotient of `P` by an open normal subgroup is a `p`-group. For a profinite group `P` this
says that `P` is a pro-`p` group. -/
def IsProP (p : ℕ) (P : Type*) [Group P] [TopologicalSpace P] : Prop :=
  ∀ U : OpenNormalSubgroup P, IsPGroup p (P ⧸ (U : Subgroup P))

/-- The part of `V` fixed by the subgroup `H`, as a subspace of `V`. -/
noncomputable def fixedPart {K P V : Type*} [Field K] [Group P] [AddCommGroup V] [Module K V]
    (ρ : Representation K P V) (H : Subgroup P) : Submodule K V :=
  Representation.invariants (ρ.comp H.subtype)

theorem main : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], p ≠ l →
    ∀ (P : Type*) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
      [T2Space P] [TotallyDisconnectedSpace P], IsProP p P →
    -- the filtration
    ∀ F : ℕ → Subgroup P, F 0 = ⊤ → (∀ i, (F i).Normal) → (∀ i, F (i + 1) ≤ F i) →
      (∀ i, IsClosed (F i : Set P)) → (⨅ i, F i) = ⊥ →
    -- the l-adic representation
    ∀ (V : Type*) [AddCommGroup V] [Module ℚ_[l] V] [FiniteDimensional ℚ_[l] V]
      [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℚ_[l] V]
      (ρ : Representation ℚ_[l] P V), Continuous (fun x : P × V => ρ x.1 x.2) →
    -- the decomposition
    ∃ W : ℕ → Submodule ℚ_[l] V,
      (∀ i, ∀ g : P, ∀ v ∈ W i, ρ g v ∈ W i) ∧
      DirectSum.IsInternal W ∧
      ∀ r : ℕ, fixedPart ρ (F r) = ⨆ i ≤ r, W i := by
  sorry

end OMA.S_mo_128611_c2
