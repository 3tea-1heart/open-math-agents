-- corrects: mo-296902
import Mathlib

/-!
# Amenable groups with solvable word problem have computable Følner sequences

Source: https://mathoverflow.net/questions/296902
Credit: @yhay81

The question asks for groups which support an invariant mean but have no explicit construction of
Følner sets. After a comment of YCor the asker makes this precise in the EDIT: "Do there exist
groups with solvable word problem which support an invariant mean without a computable Folner
sequence". The theorem below says that the answer to this specification is no: whenever a group
with solvable word problem has an invariant mean, it has a computable Følner sequence.

The former edition states the Hahn-Banach dominated extension theorem, in which no group, mean or
Følner set occurs.

Conventions. The group `G` comes with a generating family `s : α → G`, where `α` carries a
computable encoding (`Primcodable`); `α = Fin k` is the case of a finitely generated group. Words
are lists of letters `(a, true)` for `s a` and `(a, false)` for its inverse. The word problem is
solvable if it is decidable whether a word represents `1`. An invariant mean is a positive
normalized linear functional on the bounded real functions on `G` that is invariant under left
translation. A computable Følner sequence is a computable sequence of finite lists of words, the
`n`-th one listing without repetition the elements of a nonempty finite set `E n` in `G`, such that
`|g E n ∆ E n| / |E n|` tends to `0` for every `g` in `G`.

In the comments YCor points to M. Cavaleri, arXiv:1703.04133, for this result for finitely
generated groups. The first formulation of the question, about provability without the axiom of
choice, is not treated.
-/

namespace OMA.S_mo_296902_c2

open Filter Topology
open scoped Pointwise symmDiff

/-- The element of `G` represented by a word: `(a, true)` stands for `s a`, `(a, false)` for its
inverse. -/
def wordVal {G α : Type} [Group G] (s : α → G) (w : List (α × Bool)) : G :=
  (w.map fun p => if p.2 = true then s p.1 else (s p.1)⁻¹).prod

/-- The word problem for the generating family `s` is solvable. -/
def SolvableWordProblem {G α : Type} [Group G] [Primcodable α] (s : α → G) : Prop :=
  Subgroup.closure (Set.range s) = ⊤ ∧ ComputablePred fun w : List (α × Bool) => wordVal s w = 1

/-- `m` is a left invariant mean on the bounded real functions on `G`. -/
def IsInvariantMean {G : Type} [Group G] (m : lp (fun _ : G => ℝ) ⊤ →ₗ[ℝ] ℝ) : Prop :=
  (∀ f, (∀ x, 0 ≤ f x) → 0 ≤ m f) ∧ m 1 = 1 ∧
    ∀ (g : G) (f f' : lp (fun _ : G => ℝ) ⊤), (∀ x, f' x = f (g * x)) → m f' = m f

/-- `E` is a (left) Følner sequence of nonempty finite subsets of `G`. -/
def IsFolnerSeq {G : Type} [Group G] (E : ℕ → Set G) : Prop :=
  (∀ n, (E n).Finite ∧ (E n).Nonempty) ∧
    ∀ g : G, Tendsto (fun n => (((g • E n) ∆ E n).ncard : ℝ) / (E n).ncard) atTop (𝓝 0)

/-- `G` has a Følner sequence that is computable in terms of words in the generators `s`. -/
def HasComputableFolnerSeq {G α : Type} [Group G] [Primcodable α] (s : α → G) : Prop :=
  ∃ F : ℕ → List (List (α × Bool)), Computable F ∧
    (∀ n, ((F n).map (wordVal s)).Nodup) ∧
    IsFolnerSeq fun n => {x : G | x ∈ (F n).map (wordVal s)}

theorem main : ∀ (G α : Type) [Group G] [Primcodable α] (s : α → G),
    SolvableWordProblem s → (∃ m : lp (fun _ : G => ℝ) ⊤ →ₗ[ℝ] ℝ, IsInvariantMean m) →
    HasComputableFolnerSeq s := by
  sorry

end OMA.S_mo_296902_c2
