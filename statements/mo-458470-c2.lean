-- corrects: mo-458470
import Mathlib

/-!
# Commutant of irrep of `S_n` (over local field)

Source: https://mathoverflow.net/questions/458470
Credit: @yhay81

`V` is a finite-dimensional representation of `S_n` over a field `k` of characteristic zero, and
`End_{S_n}(V)` is the `k`-algebra of endomorphisms of `V` commuting with `S_n`. The question asks
how to describe this commutant when `V` is a Specht module (irreducible), what its dimension and
Hasse invariant are when `k` is a local field, and what can be said for arbitrary `V`.

The former edition only treated the permutation representation on `k^n`.

Stated here, for every field `k` of characteristic zero (so in particular for local ones), every
`n` and every `V`:
* if `V` is irreducible, each element of the commutant is a unique scalar multiple of the identity,
  and the commutant has dimension `1`. So it is `k` itself, whose Hasse invariant is trivial;
* for arbitrary `V` there are irreducible subrepresentations `W_1, …, W_m`, pairwise inequivalent,
  such that every irreducible subrepresentation of `V` is equivalent to one of them, and the
  commutant is isomorphic as a `k`-algebra to the product of the matrix algebras `M_{d_i}(k)`,
  where `d_i = dim_k Hom_{S_n}(W_i, V) > 0` is the multiplicity of `W_i` in `V`.

Comments under the question say that the commutant of a Specht module is `k`, and that in general
it is the product of the `M_{μ_i}(k)`, where the `μ_i` are the multiplicities. Specht modules are
not constructed here; as the source notes, they are irreducible, so the first part covers them.
Not treated: the source's remark that for the permutation representation on `k^n` the commutant is
the partition algebra `P_1(n)`, and its doubt whether `k` must be algebraically closed there.
-/

namespace OMA.S_mo_458470_c2

open Representation

/-- The commutant `End_{S_n}(V)` is `IntertwiningMap ρ ρ`. It consists of the scalars when `V` is
irreducible, and in general it is the product of the matrix algebras `M_{d_i}(k)`, where the `d_i`
are the multiplicities of the irreducible constituents `W_i` of `V`. -/
theorem main :
    ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (V : Type) [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] (ρ : Representation k (Equiv.Perm (Fin n)) V),
      (ρ.IsIrreducible →
        (∀ f : IntertwiningMap ρ ρ, ∃! c : k, f = c • (1 : IntertwiningMap ρ ρ)) ∧
          Module.finrank k (IntertwiningMap ρ ρ) = 1) ∧
      ∃ (m : ℕ) (W : Fin m → Subrepresentation ρ) (d : Fin m → ℕ),
        (∀ i, (W i).toRepresentation.IsIrreducible) ∧
        (∀ i j, Nonempty ((W i).toRepresentation.Equiv (W j).toRepresentation) → i = j) ∧
        (∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
          ∃ i, Nonempty (U.toRepresentation.Equiv (W i).toRepresentation)) ∧
        (∀ i, 0 < d i ∧ d i = Module.finrank k (IntertwiningMap (W i).toRepresentation ρ)) ∧
        Nonempty (IntertwiningMap ρ ρ ≃ₐ[k] (Π i, Matrix (Fin (d i)) (Fin (d i)) k)) := by
  sorry

end OMA.S_mo_458470_c2
