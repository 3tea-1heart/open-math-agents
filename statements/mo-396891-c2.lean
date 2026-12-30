-- corrects: mo-396891
import Mathlib

/-!
# Uncountable homogeneous rectangles for subsets of ω₂ × ω₂

Source: https://mathoverflow.net/questions/396891
Credit: @Rekkonnect (original statement; corrected version)

Question: "Is the polarized partition relation (ℵ₂, ℵ₂) → (ℵ₁, ℵ₁)^{1,1} consistent with MA + ¬CH?"
The relation means: for every C ⊆ ω₂ × ω₂ there are uncountable A, B ⊆ ω₂ with A × B ⊆ C or
(A × B) ∩ C = ∅. An answer is "a model of ZFC + MA + ¬CH where the relation holds, or a proof that
MA + ¬CH refutes it".

What changed. The first version stated the relation itself, in Lean's own theory, without MA or ¬CH.
It cannot be refuted there, since the relation holds under GCH (Hajnal, quoted in the source), and a
proof of it would be much stronger than what is asked. `main` now states the consistency with
MA + ¬CH. A model proves it; a proof that MA + ¬CH refutes the relation disproves it.

Consistency in Lean. "φ is consistent with ZFC" is stated as: some relation `E` on ℕ, read as
membership, satisfies ZFC (the two schemes for all first-order formulas with parameters) and φ, all
notions being taken inside the model. By the completeness and Löwenheim–Skolem theorems this is
the same as Con(ZFC + φ). The language, the axioms and the basic internal notions are copied from the
site's statements `wp-is-oca-the-open-coloring-axiom-consistent-with-2-aleph-0-aleph-2` and
`wp-consistency`, which state consistency questions in this way.

Reading of the notions, all inside the model:
* `omega`, `alephOne`, `alephTwo` are ω, ω₁, ω₂, and `reals` is the power set of ω, of size 𝔠.
  CH fails: `reals` does not inject into `alephOne`.
* MA: for every nonempty ccc preorder and every family of fewer than 𝔠 dense sets, some filter meets
  all of them. `R` is the order as a set of pairs, `GraphValue E R p q` meaning p ≤ q. As the axiom
  of choice holds, "fewer than 𝔠" is "`reals` does not inject into the family", and "uncountable" is
  "does not inject into `omega`".
* `C` is any set, of which only the pairs in ω₂ × ω₂ matter.
-/

namespace OMA.S_mo_396891_c2

open FirstOrder

abbrev Membership := ℕ → ℕ → Prop

inductive MembershipSymbol : ℕ → Type
  | mem : MembershipSymbol 2

def setLanguage : Language where
  Functions := fun _ => Empty
  Relations := MembershipSymbol

abbrev setStructure (E : Membership) : setLanguage.Structure ℕ where
  funMap f _ := Empty.elim f
  RelMap r v :=
    match r with
    | .mem => E (v 0) (v 1)

def Satisfies (E : Membership) {n : ℕ} (φ : setLanguage.Formula (Fin n))
    (v : Fin n → ℕ) : Prop :=
  letI := setStructure E
  φ.Realize v

section InternalSets

variable (E : Membership)

def IsEmptySet (a : ℕ) : Prop :=
  ∀ x, ¬ E x a

def IsSubset (a b : ℕ) : Prop :=
  ∀ x, E x a → E x b

def IsPair (p a b : ℕ) : Prop :=
  ∀ x, E x p ↔ x = a ∨ x = b

def IsUnion (u a : ℕ) : Prop :=
  ∀ x, E x u ↔ ∃ y, E y a ∧ E x y

def IsSuccessor (s a : ℕ) : Prop :=
  ∀ x, E x s ↔ E x a ∨ x = a

def IsInductive (a : ℕ) : Prop :=
  (∃ e, IsEmptySet E e ∧ E e a) ∧
  ∀ x, E x a → ∃ s, IsSuccessor E s x ∧ E s a

def IsOrderedPair (p a b : ℕ) : Prop :=
  ∃ l r, IsPair E l a a ∧ IsPair E r a b ∧ IsPair E p l r

def GraphValue (f a b : ℕ) : Prop :=
  ∃ p, E p f ∧ IsOrderedPair E p a b

/-- A function whose graph, domain and codomain are all elements of the model. -/
def IsFunction (f a b : ℕ) : Prop :=
  (∀ p, E p f → ∃ x y, E x a ∧ E y b ∧ IsOrderedPair E p x y) ∧
  ∀ x, E x a → ∃! y, E y b ∧ GraphValue E f x y

def HasBijection (a b : ℕ) : Prop :=
  ∃ f, IsFunction E f a b ∧
    ∀ y, E y b → ∃! x, E x a ∧ GraphValue E f x y

def SatisfiesSeparation : Prop :=
  ∀ (n : ℕ) (φ : setLanguage.Formula (Fin (n + 1))) (v : Fin n → ℕ) (a : ℕ),
    ∃ b, ∀ x, E x b ↔ E x a ∧ Satisfies E φ (Fin.cons x v)

def SatisfiesReplacement : Prop :=
  ∀ (n : ℕ) (φ : setLanguage.Formula (Fin (n + 2))) (v : Fin n → ℕ) (a : ℕ),
    (∀ x, E x a → ∃! y, Satisfies E φ (Fin.cons x (Fin.cons y v))) →
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ Satisfies E φ (Fin.cons x (Fin.cons y v))

/-- ZFC, with the two schemes tested on all first-order formulas with parameters. -/
def ModelsZFC : Prop :=
  (∀ a b, (∀ x, E x a ↔ E x b) → a = b) ∧
  (∃ a, IsEmptySet E a) ∧
  (∀ a b, ∃ p, IsPair E p a b) ∧
  (∀ a, ∃ u, IsUnion E u a) ∧
  (∀ a, ∃ p, ∀ x, E x p ↔ IsSubset E x a) ∧
  (∃ a, IsInductive E a) ∧
  (∀ a, (∃ x, E x a) → ∃ x, E x a ∧ ∀ y, E y a → ¬ E y x) ∧
  SatisfiesSeparation E ∧ SatisfiesReplacement E ∧
  (∀ a, (∀ x, E x a → ∃ y, E y x) →
    ∃ u f, IsUnion E u a ∧ IsFunction E f a u ∧
      ∀ x y, E x a → GraphValue E f x y → E y x)

def IsTransitiveSet (a : ℕ) : Prop :=
  ∀ x y, E x a → E y x → E y a

def IsOrdinal (a : ℕ) : Prop :=
  IsTransitiveSet E a ∧ (∀ x, E x a → IsTransitiveSet E x) ∧
    ∀ x y, E x a → E y a → x = y ∨ E x y ∨ E y x

def IsCardinal (a : ℕ) : Prop :=
  IsOrdinal E a ∧ ∀ b, E b a → ¬ HasBijection E b a

def IsOmega (a : ℕ) : Prop :=
  IsOrdinal E a ∧ IsInductive E a ∧ ∀ b, IsInductive E b → IsSubset E a b

def HasInjection (a b : ℕ) : Prop :=
  ∃ f, IsFunction E f a b ∧
    ∀ x y z, GraphValue E f x z → GraphValue E f y z → x = y

def IsNextCardinal (a b : ℕ) : Prop :=
  IsCardinal E b ∧ E a b ∧
    ∀ c, E a c → E c b → ¬ IsCardinal E c

/-- `R` is a reflexive and transitive relation on the nonempty set `P`. -/
def IsPreorderOn (P R : ℕ) : Prop :=
  (∃ p, E p P) ∧ (∀ p, E p P → GraphValue E R p p) ∧
  ∀ p q r, E p P → E q P → E r P →
    GraphValue E R p q → GraphValue E R q r → GraphValue E R p r

/-- `p` and `q` have a common lower bound in `P`. -/
def Compatible (P R p q : ℕ) : Prop :=
  ∃ r, E r P ∧ GraphValue E R r p ∧ GraphValue E R r q

/-- Every antichain (set of pairwise incompatible elements) is countable. -/
def IsCCC (omega P R : ℕ) : Prop :=
  ∀ A, IsSubset E A P → (∀ p q, E p A → E q A → p ≠ q → ¬ Compatible E P R p q) →
    HasInjection E A omega

/-- Every element of `P` has an element of `D` below it. -/
def IsDenseBelow (P R D : ℕ) : Prop :=
  IsSubset E D P ∧ ∀ p, E p P → ∃ d, E d D ∧ GraphValue E R d p

/-- `G` is a filter: nonempty, upward closed, and directed downward. -/
def IsFilterIn (P R G : ℕ) : Prop :=
  IsSubset E G P ∧ (∃ p, E p G) ∧
  (∀ p q, E p G → E q P → GraphValue E R p q → E q G) ∧
  ∀ p q, E p G → E q G → ∃ r, E r G ∧ GraphValue E R r p ∧ GraphValue E R r q

/-- Martin's axiom. -/
def ModelsMA (omega reals : ℕ) : Prop :=
  ∀ P R, IsPreorderOn E P R → IsCCC E omega P R →
    ∀ F, (∀ D, E D F → IsDenseBelow E P R D) → ¬ HasInjection E reals F →
      ∃ G, IsFilterIn E P R G ∧ ∀ D, E D F → ∃ d, E d D ∧ E d G

/-- Every set of pairs has an uncountable homogeneous rectangle in `kappa × kappa`. -/
def HasRectangles (omega kappa : ℕ) : Prop :=
  ∀ C, ∃ A B, IsSubset E A kappa ∧ IsSubset E B kappa ∧
    ¬ HasInjection E A omega ∧ ¬ HasInjection E B omega ∧
    ((∀ a b, E a A → E b B → GraphValue E C a b) ∨
      ∀ a b, E a A → E b B → ¬ GraphValue E C a b)

/-- MA + ¬CH together with the polarized partition relation at ω₂. -/
def ModelsMAWithRectangles : Prop :=
  ∃ omega alephOne alephTwo reals : ℕ, IsOmega E omega ∧
    IsNextCardinal E omega alephOne ∧ IsNextCardinal E alephOne alephTwo ∧
    (∀ a, E a reals ↔ IsSubset E a omega) ∧
    ¬ HasInjection E reals alephOne ∧ ModelsMA E omega reals ∧
    HasRectangles E omega alephTwo

end InternalSets

/-- The polarized partition relation (ℵ₂, ℵ₂) → (ℵ₁, ℵ₁) is consistent with MA + ¬CH. -/
theorem main : ∃ E : Membership, ModelsZFC E ∧ ModelsMAWithRectangles E := by
  sorry

end OMA.S_mo_396891_c2
