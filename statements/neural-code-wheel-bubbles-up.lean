import Mathlib

/-!
# Wheels bubble up: a code with a wheel has a wheel whose rim is a max-intersection face

Source: https://arxiv.org/abs/2108.04995 (Conjecture 5.10 (ii), latest revision v2 of 14 February 2023)

A. Ruys de Perez, L. F. Matusevich and A. Shiu, Wheels: a new criterion for non-convexity of neural codes. It is still
called a conjecture in https://arxiv.org/abs/2510.20323 (23 October 2025).

A code on `n` neurons is a set `C` of subsets of `[n] = {1, …, n}`, its codewords; every code contains the empty codeword
(Assumption 2.1). A maximal codeword is a codeword that is maximal for inclusion. A realization of `C` in `ℝ^d` is a
family of open sets `U_1, …, U_n` such that `c ∈ C` exactly when the atom `(⋂_{i ∈ c} U_i) ∖ (⋃_{j ∉ c} U_j)` is
nonempty. Write `U_σ = ⋂_{i ∈ σ} U_i`, with `U_∅` the whole stimulus space. A tuple `(σ₁, σ₂, σ₃, τ)` of subsets of
`[n]` is a wheel of the realization (Definition 3.1) when
- W(i): `U_{σ_j} ∩ U_{σ_k} = U_{σ₁} ∩ U_{σ₂} ∩ U_{σ₃} ≠ ∅` for all `1 ≤ j < k ≤ 3`;
- W(ii): `U_{σ₁} ∩ U_{σ₂} ∩ U_{σ₃} ∩ U_τ = ∅`;
- W(iii): if `U_τ` and `U_{σ_j} ∩ U_τ` are convex for `j = 1, 2, 3`, then there is a line segment with one endpoint in
  `U_{σ₁} ∩ U_τ` and the other in `U_{σ₃} ∩ U_τ` that also meets `U_{σ₂} ∩ U_τ`.
The sets `σ_j` are the spokes and `τ` is the rim. The tuple is a wheel of the code `C` when it is a wheel of every
realization of `C`. The neural complex `Δ(C)` consists of the subsets of codewords; its facets are the maximal codewords,
and a max-intersection face of `Δ(C)` is an intersection of two or more facets (Definition 2.4).

Conjecture 5.10 (ii): if a neural code `C` has a wheel, then `C` has a wheel `(σ₁, σ₂, σ₃, τ)` in which `τ` is a
max-intersection face of `Δ(C)`.

Conventions:
- Neurons `1, …, n` of the source are `0, …, n-1` here (`Fin n`); codewords and codes are finsets; `n` is any natural
  number.
- `Realizes C U`: every `U i` is open in `EuclideanSpace ℝ (Fin d)`, and `σ ∈ C` exactly when some point lies in `U i`
  for every `i ∈ σ` and in no other `U j`. The stimulus space is all of `ℝ^d`, which the source allows because every code
  contains the empty codeword (remark after the definition of a realization; arXiv:2510.20323 also takes realizations
  in all of `ℝ^d`), so `region U ∅` is the whole space. The hypothesis `∅ ∈ C` of `main` is Assumption 2.1.
- The dimension `d` ranges over all of `ℕ`. A single point (`d = 0`) realizes no code containing `∅` except `{∅}`, and
  `{∅}` has no wheel in any dimension, so allowing `d = 0` changes nothing.
- W(iii) uses Mathlib's closed `segment ℝ x y`. Given W(i) and W(ii), neither endpoint lies in `U_{σ₂} ∩ U_τ` and the
  two endpoints differ, so asking for an open or a nondegenerate segment would give the same notion.
- A maximal codeword is `Maximal (· ∈ C) F` (Mathlib). The facets of `Δ(C)` are the maximal codewords, as the source
  notes, so a max-intersection face is `S.inf id` for a finset `S` of at least two distinct maximal codewords. The source
  does not require it to be nonempty (arXiv:2510.20323 does); the rim of a wheel of a code is never empty (every code
  has a realization, and in it W(i) and W(ii) contradict each other when `τ = ∅`), so both readings give the same
  statement.
- The source conjectures the positive answer and `main` states it; a counterexample would prove its negation.

Not stated here: Conjecture 5.10 (i), that the rim of a wheel of `C` is never a codeword of `C`.

Credit: @cenyejinxi
-/

namespace OMA.S_neural_code_wheel_bubbles_up

/-- The open sets `U 0, …, U (n-1)` of `ℝ^d` realize the code `C`: a set `σ` of neurons is a codeword exactly when some
point lies in `U i` for every `i ∈ σ` and in no other `U j`. -/
def Realizes {n d : ℕ} (C : Finset (Finset (Fin n))) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ i, IsOpen (U i)) ∧
    ∀ σ : Finset (Fin n), σ ∈ C ↔ ∃ x : EuclideanSpace ℝ (Fin d), ∀ i, x ∈ U i ↔ i ∈ σ

/-- `U_σ`: the points that lie in `U i` for every `i ∈ σ`; for `σ = ∅` it is the whole space `ℝ^d`. -/
def region {n d : ℕ} (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) (σ : Finset (Fin n)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋂ i ∈ σ, U i

/-- `(σ₁, σ₂, σ₃, τ)` is a wheel of the realization `U` (Definition 3.1): conditions W(i), W(ii) and W(iii). -/
def IsWheelOf {n d : ℕ} (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) (σ₁ σ₂ σ₃ τ : Finset (Fin n)) : Prop :=
  (region U σ₁ ∩ region U σ₂ = region U σ₁ ∩ region U σ₂ ∩ region U σ₃ ∧
      region U σ₁ ∩ region U σ₃ = region U σ₁ ∩ region U σ₂ ∩ region U σ₃ ∧
      region U σ₂ ∩ region U σ₃ = region U σ₁ ∩ region U σ₂ ∩ region U σ₃ ∧
      (region U σ₁ ∩ region U σ₂ ∩ region U σ₃).Nonempty) ∧
    region U σ₁ ∩ region U σ₂ ∩ region U σ₃ ∩ region U τ = ∅ ∧
    ((Convex ℝ (region U τ) ∧ Convex ℝ (region U σ₁ ∩ region U τ) ∧
        Convex ℝ (region U σ₂ ∩ region U τ) ∧ Convex ℝ (region U σ₃ ∩ region U τ)) →
      ∃ x ∈ region U σ₁ ∩ region U τ, ∃ y ∈ region U σ₃ ∩ region U τ,
        (segment ℝ x y ∩ (region U σ₂ ∩ region U τ)).Nonempty)

/-- `(σ₁, σ₂, σ₃, τ)` is a wheel of the code `C`: a wheel of every realization of `C`, in every dimension. -/
def IsWheel {n : ℕ} (C : Finset (Finset (Fin n))) (σ₁ σ₂ σ₃ τ : Finset (Fin n)) : Prop :=
  ∀ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))), Realizes C U → IsWheelOf U σ₁ σ₂ σ₃ τ

/-- `τ` is a max-intersection face of the neural complex of `C`: the intersection of two or more distinct maximal
codewords of `C`. -/
def IsMaxIntersectionFace {n : ℕ} (C : Finset (Finset (Fin n))) (τ : Finset (Fin n)) : Prop :=
  ∃ S : Finset (Finset (Fin n)), 2 ≤ S.card ∧ (∀ F ∈ S, Maximal (· ∈ C) F) ∧ S.inf id = τ

/-- Conjecture 5.10 (ii): if a code has a wheel, it has a wheel whose rim is a max-intersection face. -/
theorem main : ∀ (n : ℕ) (C : Finset (Finset (Fin n))), ∅ ∈ C →
    (∃ σ₁ σ₂ σ₃ τ : Finset (Fin n), IsWheel C σ₁ σ₂ σ₃ τ) →
    ∃ σ₁ σ₂ σ₃ τ : Finset (Fin n), IsWheel C σ₁ σ₂ σ₃ τ ∧ IsMaxIntersectionFace C τ := by
  sorry

end OMA.S_neural_code_wheel_bubbles_up
