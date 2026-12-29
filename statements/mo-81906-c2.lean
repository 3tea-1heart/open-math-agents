-- corrects: mo-81906
import Mathlib

/-!
# Zeros of integer polynomials in a finitely generated subgroup of ℂˣ

Source: https://mathoverflow.net/questions/81906
Credit: @sturdy4days (original statement and encoding of polynomials; corrected version)

Question: "Let Γ be a *fixed* finitely generated subgroup of the multiplicative group ℂ*. Is the
following problem decidable: given P ∈ ℤ[x₁, …, x_k] (any k), decide whether P has a zero
(x₁, …, x_k) ∈ Γᵏ?" An answer is "an algorithm (for every finitely generated Γ) with proof of
correctness, or a group Γ for which the problem is undecidable".

What changed. The first version asked for one program that works for all Γ at once and receives a
presentation of Γ as part of its input. The question fixes Γ first: the program may depend on Γ, and
only the polynomial (with its number of variables) is input. The order of the quantifiers is now
"for all Γ there is a program". In this way a disproof gives a group Γ whose problem is undecidable,
the second accepted answer; a disproof of the first version did not. As Γ is not an input any more,
no presentation is needed (the source does not specify one) and `Presents` is removed.

A finitely generated subgroup is the closure of the range of a finite family `γ : Fin r → ℂˣ`.
For `k = 0` the polynomial is an integer constant, and `HasZero` says that it is `0`.
-/

namespace OMA.S_mo_81906_c2

/-- A polynomial is a list of integer coefficients paired with monomials.
A monomial lists its variable indices with repetition; the empty list represents 1. -/
abbrev PolyCode (k : ℕ) := List (ℤ × List (Fin k))

/-- The value of the given sum of monomials. -/
def evalCode {k : ℕ} {R : Type*} [CommRing R] (p : PolyCode k) (x : Fin k → R) : R :=
  (p.map fun term => (term.1 : R) * (term.2.map x).prod).sum

/-- Encode the number of variables and the polynomial to test. -/
def inputCode {k : ℕ} (p : PolyCode k) : ℕ :=
  Encodable.encode (k, p)

/-- Each of the k coordinates is a member of the same multiplicative subgroup. -/
def HasZero {r k : ℕ} (γ : Fin r → ℂˣ) (p : PolyCode k) : Prop :=
  ∃ x : Fin k → ℂˣ, (∀ i, x i ∈ Subgroup.closure (Set.range γ)) ∧
    evalCode p (fun i => (x i : ℂ)) = 0

/-- For every finitely generated subgroup of `ℂˣ` some program halts on every integer polynomial and
decides whether it has a zero with all coordinates in the subgroup. -/
theorem main :
    ∀ (r : ℕ) (γ : Fin r → ℂˣ), ∃ program : Nat.Partrec.Code, ∀ (k : ℕ) (p : PolyCode k),
      ∃ b : Bool, b.toNat ∈ program.eval (inputCode p) ∧
        (b = true ↔ HasZero γ p) := by
  sorry

end OMA.S_mo_81906_c2
