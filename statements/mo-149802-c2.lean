-- corrects: mo-149802
import Mathlib

/-!
# The Kleene theorem for finite congruences

Source: https://mathoverflow.net/questions/149802
Credit: @yhay81

The source asks for a direct proof, without automata, of the proposition: a language `L` consists
of classes of a finite congruence iff it is regular. This edition states that proposition.
The former edition stated the equivalence with acceptance by a finite automaton, which the source
quotes as background; its formal statement did not mention regular languages.

Conventions. The alphabet `α` is finite, which the source leaves unsaid; over an infinite alphabet
the set of all one-letter words consists of classes of a finite congruence but has no regular
expression. The empty word is allowed, and `α` may be empty. A finite congruence is a
congruence `c` of the free monoid of words over `α` (Mathlib's `Con`) with finitely many classes,
and `L` consists of classes of `c` when `L` is the union of a set `S` of classes. Regular means
given by a regular expression, as the asker confirms in a comment under the question; here this is
Mathlib's `RegularExpression`, built from the empty language, the empty word and single letters by
union, product and Kleene star.

The wish that the proof avoid automata concerns the method and is not part of the formal
statement. The Lean proof written for this edition uses no automata: one direction counts left
quotients of languages, the other solves a linear system of language equations by Arden's rule.
-/

namespace OMA.S_mo_149802_c2

universe u

/-- `L` consists of classes of a finite congruence: there are a congruence `c` on the free monoid
of words with finitely many classes and a set `S` of classes whose union is `L`. -/
def ConsistsOfClasses {α : Type u} (L : Language α) : Prop :=
  ∃ c : Con (FreeMonoid α), Finite c.Quotient ∧
    ∃ S : Set c.Quotient, ∀ w : List α, w ∈ L ↔ (FreeMonoid.ofList w : c.Quotient) ∈ S

/-- `L` is regular: it is the language of a regular expression. -/
def IsRegularSet {α : Type u} (L : Language α) : Prop :=
  ∃ P : RegularExpression α, P.matches' = L

theorem main : ∀ (α : Type u) [Finite α] (L : Language α),
    ConsistsOfClasses L ↔ IsRegularSet L := by
  sorry

end OMA.S_mo_149802_c2
