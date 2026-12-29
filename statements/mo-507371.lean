import Mathlib

/-!
# How class-Berkeley cardinal compares to SuperReinhardt cardinal?

Source: https://mathoverflow.net/questions/507371
Credit: @SirMacke

The source asks: 1. is the existence of a class-Berkeley cardinal consistent (in Morse-Kelley class
theory without choice)? 2. if so, how does it compare with a super-Reinhardt cardinal? `main` states
question 1, in its positive form (the answer is not known). Question 2 names no single proposition (a
direct implication or a comparison of consistency strength), so it is not formalized here.

Theory: Morse-Kelley class theory in one sort (classes; sets are the classes that are members),
with Replacement for class functions in place of limitation of size, and without choice.
Consistency is stated as the existence of a countable model `(ℕ, E)` (completeness and
Löwenheim-Skolem). Elementarity of a class embedding `j : M → M` is the internal notion of the
theory, given by a satisfaction class for `(M, ∈)`; codes and assignments are those of the model.
-/

namespace OMA.S_mo_507371

open FirstOrder

inductive MembershipSymbol : ℕ → Type
  | mem : MembershipSymbol 2

/-- The language of class theory: one binary relation symbol. -/
def classLanguage : Language where
  Functions := fun _ => Empty
  Relations := MembershipSymbol

abbrev classStructure (E : ℕ → ℕ → Prop) : classLanguage.Structure ℕ where
  funMap f _ := Empty.elim f
  RelMap r v :=
    match r with
    | .mem => E (v 0) (v 1)

/-- Satisfaction in `(ℕ, E)`; quantifiers range over all classes. -/
def Satisfies (E : ℕ → ℕ → Prop) {n : ℕ} (φ : classLanguage.Formula (Fin n))
    (v : Fin n → ℕ) : Prop :=
  letI := classStructure E
  φ.Realize v

section Notions

variable (E : ℕ → ℕ → Prop)

def IsSet (a : ℕ) : Prop := ∃ b, E a b

def IsEmptySet (a : ℕ) : Prop := IsSet E a ∧ ∀ x, ¬ E x a

/-- `p = {a, b}` as a set. -/
def IsPair (p a b : ℕ) : Prop := IsSet E p ∧ ∀ x, E x p ↔ x = a ∨ x = b

/-- `z = (a, b)`, the Kuratowski pair. -/
def IsOrdPair (z a b : ℕ) : Prop :=
  ∃ s t, IsPair E s a a ∧ IsPair E t a b ∧ IsPair E z s t

/-- The pair `(a, b)` belongs to the class `R`. -/
def Rel (R a b : ℕ) : Prop := ∃ z, IsOrdPair E z a b ∧ E z R

/-- `s = a ∪ {a}`. -/
def IsSucc (s a : ℕ) : Prop := IsSet E s ∧ ∀ x, E x s ↔ E x a ∨ x = a

def IsInductive (a : ℕ) : Prop :=
  (∃ e, IsEmptySet E e ∧ E e a) ∧ ∀ x, E x a → ∃ s, IsSucc E s x ∧ E s a

/-- `w = ω`, the least inductive set. -/
def IsOmega (w : ℕ) : Prop :=
  IsSet E w ∧ IsInductive E w ∧ ∀ a, IsInductive E a → ∀ x, E x w → E x a

/-- Morse-Kelley class theory without choice. -/
def ModelsMKWithoutChoice : Prop :=
  -- extensionality for classes
  (∀ a b, (∀ x, E x a ↔ E x b) → a = b) ∧
  -- impredicative class comprehension, with class parameters
  (∀ (n : ℕ) (φ : classLanguage.Formula (Fin (n + 1))) (v : Fin n → ℕ),
    ∃ b, ∀ x, E x b ↔ IsSet E x ∧ Satisfies E φ (Fin.cons x v)) ∧
  -- pairing
  (∀ a b, IsSet E a → IsSet E b → ∃ p, IsPair E p a b) ∧
  -- union
  (∀ a, IsSet E a → ∃ u, IsSet E u ∧ ∀ x, E x u ↔ ∃ y, E y a ∧ E x y) ∧
  -- power set
  (∀ a, IsSet E a → ∃ p, IsSet E p ∧ ∀ x, E x p ↔ IsSet E x ∧ ∀ y, E y x → E y a) ∧
  -- infinity
  (∃ a, IsSet E a ∧ IsInductive E a) ∧
  -- foundation for classes
  (∀ a, (∃ x, E x a) → ∃ x, E x a ∧ ∀ y, E y a → ¬ E y x) ∧
  -- replacement: the image of a set under a (partial) class function is a set
  (∀ F a, IsSet E a → (∀ x y z, Rel E F x y → Rel E F x z → y = z) →
    ∃ b, IsSet E b ∧ ∀ y, E y b ↔ ∃ x, E x a ∧ Rel E F x y)

/-- `F` is a class function from the class `A` to the class `B`. -/
def IsFun (F A B : ℕ) : Prop :=
  (∀ z, E z F → ∃ x y, E x A ∧ E y B ∧ IsOrdPair E z x y) ∧
  ∀ x, E x A → ∃! y, Rel E F x y

def IsTransitive (M : ℕ) : Prop := ∀ x, E x M → ∀ y, E y x → E y M

def IsOrdinal (a : ℕ) : Prop :=
  IsSet E a ∧ IsTransitive E a ∧ ∀ x, E x a → IsTransitive E x

/-- An ordinal that is not the image of any smaller ordinal. -/
def IsCardinal (k : ℕ) : Prop :=
  IsOrdinal E k ∧ ∀ a, E a k → ¬ ∃ F, IsFun E F a k ∧ ∀ y, E y k → ∃ x, Rel E F x y

/-- `t` is the von Neumann numeral `m`, used as a tag. -/
def IsNumeral : ℕ → ℕ → Prop
  | 0, t => IsEmptySet E t
  | m + 1, t => ∃ s, IsNumeral m s ∧ IsSucc E t s

/-- `c = (m, (a, b))`, the code with tag `m`. Tags: `0` is `x_a ∈ x_b`, `1` is `x_a = x_b`,
`2` is `a → b`, and `3` is `∀ x_a, b`. -/
def IsCode (m c a b : ℕ) : Prop :=
  ∃ t p, IsNumeral E m t ∧ IsOrdPair E p a b ∧ IsOrdPair E c t p

/-- `c` codes a formula: it lies in every class closed under the formation rules. -/
def IsFormulaCode (w c : ℕ) : Prop :=
  ∀ X,
    (∀ d a b, E a w → E b w → IsCode E 0 d a b ∨ IsCode E 1 d a b → E d X) →
    (∀ d a b, E a X → E b X → IsCode E 2 d a b → E d X) →
    (∀ d a b, E a w → E b X → IsCode E 3 d a b → E d X) →
    E c X

/-- `s : ω → M` is an assignment, as a set. -/
def IsAssignment (w M s : ℕ) : Prop := IsSet E s ∧ IsFun E s w M

/-- `s'` agrees with `s` off the index `i`. -/
def AgreeOff (w s s' i : ℕ) : Prop :=
  ∀ k, E k w → k ≠ i → ∀ x, Rel E s k x ↔ Rel E s' k x

/-- `T` is a satisfaction class for `(M, ∈)`: Tarski's clauses. -/
def IsSatisfaction (w M T : ℕ) : Prop :=
  ∀ s, IsAssignment E w M s →
    (∀ c a b, E a w → E b w → IsCode E 0 c a b →
      (Rel E T c s ↔ ∃ x y, Rel E s a x ∧ Rel E s b y ∧ E x y)) ∧
    (∀ c a b, E a w → E b w → IsCode E 1 c a b →
      (Rel E T c s ↔ ∃ x, Rel E s a x ∧ Rel E s b x)) ∧
    (∀ c a b, IsFormulaCode E w a → IsFormulaCode E w b → IsCode E 2 c a b →
      (Rel E T c s ↔ (Rel E T a s → Rel E T b s))) ∧
    (∀ c a b, E a w → IsFormulaCode E w b → IsCode E 3 c a b →
      (Rel E T c s ↔ ∀ s', IsAssignment E w M s' → AgreeOff E w s s' a → Rel E T b s'))

/-- `j : M → M` is an elementary embedding of `(M, ∈)`. -/
def IsElementary (j M : ℕ) : Prop :=
  IsFun E j M M ∧ ∃ w T, IsOmega E w ∧ IsSatisfaction E w M T ∧
    ∀ c s s', IsFormulaCode E w c → IsAssignment E w M s → IsAssignment E w M s' →
      (∀ i x y, E i w → Rel E s i x → Rel E j x y → Rel E s' i y) →
      (Rel E T c s ↔ Rel E T c s')

/-- `m` is the critical point of `j`: the least ordinal moved. -/
def IsCrit (j m : ℕ) : Prop :=
  IsOrdinal E m ∧ (∃ y, Rel E j m y ∧ y ≠ m) ∧ ∀ x, E x m → Rel E j x x

/-- `k` is class-Berkeley. The cardinal `0` is excluded: it satisfies the condition vacuously
(there is no `a < 0`). No other finite cardinal satisfies it. -/
def IsClassBerkeley (k : ℕ) : Prop :=
  IsCardinal E k ∧ (∃ x, E x k) ∧ ∀ M, IsTransitive E M → E k M → ∀ a, E a k →
    ∃ j m, IsElementary E j M ∧ IsCrit E j m ∧ E a m ∧ E m k

end Notions

/-- Question 1: is Morse-Kelley without choice plus a class-Berkeley cardinal consistent? -/
theorem main : ∃ E : ℕ → ℕ → Prop, ModelsMKWithoutChoice E ∧ ∃ k, IsClassBerkeley E k := by
  sorry

end OMA.S_mo_507371
