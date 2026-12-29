-- corrects: mse-5124478
import Mathlib

/-!
# An aleph_0-categorical variety that is not term-equivalent to the known ones

Source: https://math.stackexchange.com/questions/5124478/is-there-a-classification-of-aleph-0-categorical-varieties
Credit: @yhay81

A variety is `ℵ₀`-categorical if it has a unique algebra of cardinality `ℵ₀`. The source lists the
varieties of sets, of pointed sets, and, for a finite field `K`, of `K`-affine spaces and of
`K`-vector spaces. It asks whether there is an `ℵ₀`-categorical variety in a countable language
whose category is not equivalent to that of a listed one, `Or one that is not term-equivalent to
one of the above, if that's easier to answer`. This edition states the second form: some
`ℵ₀`-categorical variety in a countable language is term-equivalent to none of the listed varieties.

Not treated: the form about equivalence of categories, and the question whether there is a
classification, in countable languages or in general. The example used in the proof (algebras
`Y × Y` with the operations `(a, b) * (c, d) = (a, d)` and `(a, b) ↦ (b, a)`) does not settle the
form about categories, because its category is equivalent to that of nonempty sets.

The former edition was about equivalence of categories, but it could be satisfied by the variety of
one constant unary operation, which differs from pointed sets only by the empty algebra. Here that
variety counts as term-equivalent to pointed sets.

Conventions. Algebras are nonempty. Two classes of algebras are term-equivalent if the basic
operations of each can be defined by terms of the other, so that the two passages between algebras
on the same underlying set are inverse to each other. A constant may be defined by a unary term
whose value is the same for all arguments, so that it does not matter whether a constant is given
as a nullary or as a constant unary operation. Vector spaces have the operations zero, sum and
multiplication by each scalar; affine spaces have all affine combinations.
-/

namespace OMA.S_mse_5124478_c2

open FirstOrder Cardinal

/-- A class of algebras in the language `L`: a property of `L`-structures. -/
abbrev AlgClass (L : FirstOrder.Language.{0, 0}) := ∀ A : Type, L.Structure A → Prop

/-- The variety defined by a set `E` of identities: the nonempty `L`-algebras in which
every identity of `E` holds. -/
def Variety {L : FirstOrder.Language.{0, 0}} (E : Set (L.Term ℕ × L.Term ℕ)) : AlgClass L :=
  fun A _ => Nonempty A ∧ ∀ e ∈ E, ∀ v : ℕ → A, e.1.realize v = e.2.realize v

/-- There is exactly one algebra of cardinality `ℵ₀` in the class, up to isomorphism. -/
def IsAleph0Categorical {L : FirstOrder.Language.{0, 0}} (V : AlgClass L) : Prop :=
  (∃ (A : Type) (S : L.Structure A), V A S ∧ #A = ℵ₀) ∧
  ∀ (A B : Type) (S : L.Structure A) (T : L.Structure B),
    V A S → V B T → #A = ℵ₀ → #B = ℵ₀ → Nonempty (A ≃[L] B)

/-- The operations of the `L`-algebra `S` are defined by the terms `I` in the `L'`-algebra `T` on
the same underlying set. The term for an `n`-ary symbol has one spare variable, the last one, and
its value must not depend on it; so a constant may be defined by a unary term. -/
def Interprets {L L' : FirstOrder.Language.{0, 0}}
    (I : ∀ n, L.Functions n → L'.Term (Fin (n + 1))) {A : Type}
    (S : L.Structure A) (T : L'.Structure A) : Prop :=
  ∀ (n : ℕ) (f : L.Functions n) (x : Fin n → A) (a : A),
    S.funMap f x = (I n f).realize (Fin.snoc x a : Fin (n + 1) → A)

/-- Term equivalence of two classes of algebras (in languages without relation symbols). -/
def TermEquivalent {L L' : FirstOrder.Language.{0, 0}} (V : AlgClass L) (W : AlgClass L') : Prop :=
  ∃ (I : ∀ n, L.Functions n → L'.Term (Fin (n + 1)))
    (J : ∀ n, L'.Functions n → L.Term (Fin (n + 1))),
    (∀ A S, V A S → ∃ T, W A T ∧ Interprets I S T ∧ Interprets J T S) ∧
    (∀ A T, W A T → ∃ S, V A S ∧ Interprets I S T ∧ Interprets J T S)

/-- The variety of sets: no operations, no identities. -/
def Sets : AlgClass FirstOrder.Language.empty := Variety ∅

/-- One constant symbol. -/
inductive PointOp : ℕ → Type
  | point : PointOp 0

/-- The language with one constant symbol. -/
def pointLang : FirstOrder.Language.{0, 0} := ⟨PointOp, fun _ => Empty⟩

/-- The variety of pointed sets: one constant, no identities. -/
def PointedSets : AlgClass pointLang := Variety ∅

/-- The operation symbols of `K`-vector spaces. -/
inductive VecOp (K : Type) : ℕ → Type
  | zero : VecOp K 0
  | add : VecOp K 2
  | smul (c : K) : VecOp K 1

/-- The language of `K`-vector spaces. -/
def vecLang (K : Type) : FirstOrder.Language.{0, 0} := ⟨VecOp K, fun _ => Empty⟩

/-- The `K`-vector spaces, as algebras in the language `vecLang K`. -/
def VectorSpaces (K : Type) [Field K] : AlgClass (vecLang K) := fun A S =>
  ∃ (_ : AddCommGroup A) (_ : Module K A),
    (∀ x, S.funMap (VecOp.zero : VecOp K 0) x = 0) ∧
    (∀ x, S.funMap (VecOp.add : VecOp K 2) x = x 0 + x 1) ∧
    (∀ (c : K) x, S.funMap (VecOp.smul c : VecOp K 1) x = c • x 0)

/-- The language of `K`-affine spaces: an `n`-ary symbol for each `n`-tuple of weights
with sum `1`. -/
def affLang (K : Type) [Field K] : FirstOrder.Language.{0, 0} :=
  ⟨fun n => {w : Fin n → K // ∑ i, w i = 1}, fun _ => Empty⟩

/-- The `K`-affine spaces, as algebras whose operations are the affine combinations. -/
def AffineSpaces (K : Type) [Field K] : AlgClass (affLang K) := fun A S =>
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V) (_ : AddTorsor V A),
    ∀ (n : ℕ) (w : {w : Fin n → K // ∑ i, w i = 1}) (x : Fin n → A),
      S.funMap (show (affLang K).Functions n from w) x =
        Finset.univ.affineCombination K x w.1

/-- Some `ℵ₀`-categorical variety in a countable language is term-equivalent neither to sets, nor
to pointed sets, nor to the affine or vector spaces over a finite field. -/
theorem main :
    ∃ (L : FirstOrder.Language.{0, 0}) (_ : L.IsAlgebraic) (_ : Countable (Σ n, L.Functions n))
      (E : Set (L.Term ℕ × L.Term ℕ)),
      IsAleph0Categorical (Variety E) ∧
      ¬ TermEquivalent (Variety E) Sets ∧
      ¬ TermEquivalent (Variety E) PointedSets ∧
      (∀ (K : Type) [Field K] [Finite K], ¬ TermEquivalent (Variety E) (AffineSpaces K)) ∧
      (∀ (K : Type) [Field K] [Finite K], ¬ TermEquivalent (Variety E) (VectorSpaces K)) := by
  sorry

end OMA.S_mse_5124478_c2
