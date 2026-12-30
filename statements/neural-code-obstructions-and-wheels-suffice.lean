import Mathlib

/-!
# Do local obstructions and wheels explain every non-convex neural code?

Source: https://arxiv.org/abs/2510.20323 (v1, 23 October 2025), Remark 2.33

S. Ahmed, N. Crepeau, G. Flores, O. Isekenegbe, D. Perez and A. Shiu, Convexity of neural codes with four maximal
codewords. Remark 2.33 asks whether, for codes with more than four maximal codewords, wheels and local obstructions
together characterize convexity, and says that the question is open. Wheels are Definition 2.14 there (Definition 3.1 of
https://arxiv.org/abs/2108.04995); local obstructions are Definition 2.22.

Conventions:
* neurons are `Fin n` (the source uses `1, ..., n`); a code is a set of subsets of `Fin n` that contains the empty set;
* a realization consists of open subsets of `ℝ^d`, for any `d`; the stimulus space is all of `ℝ^d`;
* a wheel of a code is a wheel of every realization of the code, in every dimension;
* the link of a face is its geometric realization inside the standard simplex; for a maximal codeword it is empty, hence not
  contractible;
* a convex code is known to have neither a local obstruction nor a wheel, so only the other implication is stated;
* the number of maximal codewords is not restricted. For at most four maximal codewords the statement is Conjecture 1.1 of
  the source; a refutation of `main` settles Remark 2.33 only if its code has at least five maximal codewords.

The definitions follow the draft text given on the page of the problem.
-/

namespace OMA.S_neural_code_obstructions_and_wheels_suffice

/-- The open sets `U 0, …, U (n-1)` of `ℝ^d` realize the code `C`: a set `σ` of neurons is a codeword exactly when some
point lies in `U i` for every `i ∈ σ` and in no other `U j`. -/
def Realizes {n d : ℕ} (C : Set (Finset (Fin n))) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ i, IsOpen (U i)) ∧
    ∀ σ : Finset (Fin n), σ ∈ C ↔ ∃ x : EuclideanSpace ℝ (Fin d), ∀ i, x ∈ U i ↔ i ∈ σ

/-- The code is convex: some dimension has convex open sets that realize it. -/
def IsConvexCode {n : ℕ} (C : Set (Finset (Fin n))) : Prop :=
  ∃ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))), Realizes C U ∧ ∀ i, Convex ℝ (U i)

/-- `U_σ`: the points that lie in `U i` for every `i ∈ σ` (the whole space when `σ` is empty). -/
def region {n d : ℕ} (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) (σ : Finset (Fin n)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i ∈ σ, x ∈ U i}

/-- `(a, b, c, t)` is a wheel of the realization `U` (Definition 3.1 of the source): conditions W(i), W(ii), W(iii). -/
def IsWheelOf {n d : ℕ} (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) (a b c t : Finset (Fin n)) : Prop :=
  (region U a ∩ region U b = region U a ∩ region U b ∩ region U c ∧
    region U a ∩ region U c = region U a ∩ region U b ∩ region U c ∧
    region U b ∩ region U c = region U a ∩ region U b ∩ region U c ∧
    (region U a ∩ region U b ∩ region U c).Nonempty) ∧
  region U a ∩ region U b ∩ region U c ∩ region U t = ∅ ∧
  (Convex ℝ (region U t) → Convex ℝ (region U a ∩ region U t) → Convex ℝ (region U b ∩ region U t) →
    Convex ℝ (region U c ∩ region U t) →
    ∃ x ∈ region U a ∩ region U t, ∃ y ∈ region U c ∩ region U t,
      (segment ℝ x y ∩ (region U b ∩ region U t)).Nonempty)

/-- A wheel of the code: a wheel of every realization of it by open sets, in every dimension. -/
def IsWheel {n : ℕ} (C : Set (Finset (Fin n))) (a b c t : Finset (Fin n)) : Prop :=
  ∀ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))), Realizes C U → IsWheelOf U a b c t

/-- The geometric realization of the link of `σ` in the simplicial complex of the code: the points of the standard simplex
whose support is disjoint from `σ` and lies with `σ` in one codeword. It is empty when `σ` is a maximal codeword. -/
def Link {n : ℕ} (C : Set (Finset (Fin n))) (σ : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∃ c ∈ C, σ ⊆ c ∧ ∀ i, x i ≠ 0 → i ∈ c ∧ i ∉ σ}

/-- No local obstruction: every nonempty face whose link is not contractible is a codeword. -/
def NoLocalObstruction {n : ℕ} (C : Set (Finset (Fin n))) : Prop :=
  ∀ σ : Finset (Fin n), σ.Nonempty → (∃ c ∈ C, σ ⊆ c) → ¬ ContractibleSpace (Link C σ) → σ ∈ C

/-- A code with no local obstruction and no wheel is convex. -/
theorem main : ∀ (n : ℕ) (C : Set (Finset (Fin n))), ∅ ∈ C → NoLocalObstruction C →
    (∀ a b c t : Finset (Fin n), ¬ IsWheel C a b c t) → IsConvexCode C := by
  sorry

end OMA.S_neural_code_obstructions_and_wheels_suffice
