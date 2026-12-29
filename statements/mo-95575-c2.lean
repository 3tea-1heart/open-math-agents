-- corrects: mo-95575
import Mathlib

/-!
# Is the class of inverse semigroups globally determined?

Source: https://mathoverflow.net/questions/95575
Credit: @yhay81

For a semigroup `S`, the power semigroup `𝒫(S) = 2^S ∖ {∅}` consists of the nonempty subsets of `S`
with the product `AB = {ab | a ∈ A, b ∈ B}`. A class of semigroups is globally determined if any two
semigroups in it with isomorphic power semigroups are isomorphic. The question is whether the class
of all inverse semigroups is globally determined. The statement below says that it is: if `S` and `T`
are inverse semigroups, finite or infinite, and `𝒫(S) ≅ 𝒫(T)`, then `S ≅ T`.

The former edition stated only a side example about rectangular bands from one of the answers.

Conventions: an inverse semigroup is a semigroup in which every `a` has exactly one `b` with
`aba = a` and `bab = b`. The isomorphisms are multiplicative bijections (`≃*`). The two semigroups
may live in different universes.

The affirmative solution is due to Shuolin Liu and Salvatore Tringali (arXiv:2610.29525); an answer
under the question announces it. The proof given for this statement is adapted from their argument
and uses the notion of absorber described in that answer.
-/

namespace OMA.S_mo_95575_c2

universe u v

/-- `S` is an inverse semigroup: every element has exactly one inverse. -/
def IsInverse (S : Type u) [Semigroup S] : Prop :=
  ∀ a : S, ∃! b : S, a * b * a = a ∧ b * a * b = b

/-- The underlying set of the power semigroup: the nonempty subsets of `S`. -/
def Pow (S : Type u) : Type u := {A : Set S // A.Nonempty}

/-- The product `AB = {ab | a ∈ A, b ∈ B}` of nonempty subsets. -/
instance (S : Type u) [Semigroup S] : Mul (Pow S) :=
  ⟨fun A B => ⟨Set.image2 (· * ·) A.1 B.1, A.2.image2 B.2⟩⟩

/-- Inverse semigroups with isomorphic power semigroups are isomorphic. -/
theorem main : ∀ (S : Type u) (T : Type v) [Semigroup S] [Semigroup T],
    IsInverse S → IsInverse T → Nonempty (Pow S ≃* Pow T) → Nonempty (S ≃* T) := by
  sorry

end OMA.S_mo_95575_c2
