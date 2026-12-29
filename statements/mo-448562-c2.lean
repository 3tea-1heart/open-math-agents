-- corrects: mo-448562
import Mathlib

/-!
# MathOverflow 448562: roots of `f` mod `p` and roots of `f` fixed by the Artin symbol

Source: https://mathoverflow.net/questions/448562
Credit: @yhay81

The source: `f ∈ ℤ[X]` is monic and irreducible of degree `> 1`, `K` is the splitting field of `f`
over `ℚ`, `p` is a rational prime unramified in `K`, and `σ_p` is the conjugacy class in `Gal(K/ℚ)`
of the Frobenius automorphisms associated to the primes above `p`. Is it true that `f(x) ≡ 0 (mod p)`
has a solution if and only if `σ_p` fixes some root of `f`? After a comment by Joachim König, the
asker's edit adds the condition that `f mod p` is separable, and a later comment of the asker confirms
the setting: `p` is unramified in `K` and `f mod p` is separable. This is the statement below.

The former edition omits the condition that `f mod p` is separable. Without it the equivalence fails:
König's comment gives `X ^ 2 + 3` at `p = 2`. This edition does not treat that version.

Conventions. `K` is any number field that is a splitting field of `f` over `ℚ`. `IsArithFrobAt ℤ σ P`
says that `σ x ≡ x ^ p (mod P)` for every algebraic integer `x` of `K`. Since `σ_p` is a conjugacy
class, `σ_p` fixes some root can be read as: every element of `σ_p` fixes a root (which may depend on
the element), or as: some element of `σ_p` fixes a root. The equivalence is stated for both readings.

The argument is the one indicated in the source: the asker's proof of the if part, and König's remark
that for separable `f mod p` the action of Frobenius on the roots of `f` can be identified with its
action on the roots mod `p`.
-/

namespace OMA.S_mo_448562_c2

open Polynomial NumberField

/-- The Artin symbol of `p` in `K`: the set of the Frobenius automorphisms in `Gal(K/ℚ)` at the
prime ideals `P` of the ring of integers of `K` lying above `p`. -/
def artinSymbol (K : Type) [Field K] [NumberField K] (p : ℕ) : Set (K ≃ₐ[ℚ] K) :=
  {σ | ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P.LiesOver (Ideal.span {(p : ℤ)}) ∧ IsArithFrobAt ℤ σ P}

theorem main :
    ∀ f : ℤ[X], f.Monic → Irreducible f → 1 < f.natDegree →
      ∀ (K : Type) [Field K] [NumberField K] [IsSplittingField ℚ K (f.map (Int.castRingHom ℚ))],
        ∀ p : ℕ, p.Prime → Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) →
          (f.map (Int.castRingHom (ZMod p))).Separable →
            ((∃ x : ZMod p, (f.map (Int.castRingHom (ZMod p))).IsRoot x) ↔
              ∀ σ ∈ artinSymbol K p, ∃ β : K, aeval β f = 0 ∧ σ β = β) ∧
            ((∃ x : ZMod p, (f.map (Int.castRingHom (ZMod p))).IsRoot x) ↔
              ∃ σ ∈ artinSymbol K p, ∃ β : K, aeval β f = 0 ∧ σ β = β) := by
  sorry

end OMA.S_mo_448562_c2
