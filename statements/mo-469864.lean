import Mathlib

/-!
# In finite model theory, is "invariant FOL with ε-operator" unavoidably second-order?

Source: https://mathoverflow.net/questions/469864
Credit: @SirMacke

All structures are finite (and, as usual in model theory, nonempty).

* `EpsSyn L true n` / `EpsSyn L false n`: formulas / terms of first-order logic over `L` extended by
  Hilbert's ε-operator, with `n` free variables (de Bruijn style as in Mathlib's `BoundedFormula`:
  `all φ` and `eps φ` bind the last variable `Fin.last n`).
* An ε-operator on `M` is a choice function `ε : Set M → M` with `ε A ∈ A` for every nonempty `A`
  (Hilbert's convention: `ε ∅` is arbitrary). The term `eps φ` denotes `ε {a | φ(a)}`.
* `EpsInvElementary L K`: `K` is the class of finite models of an ε-sentence whose truth on finite
  structures does not depend on the ε-operator.
* `PhiInvElementary φ L K` (for a first-order `Σ`-sentence `φ`): there is a `Σ ⊔ Π`-sentence `θ` such
  that for every finite `Π`-structure `M`: `M ∈ K` ↔ some expansion of `M` satisfies `θ ∧ φ` ↔ every
  expansion of `M` satisfying `φ` satisfies `θ`. Expansions of `M` are the `Σ`-structures on `M`,
  combined with the given `Π`-structure through `Language.sumStructure` (so `Σ`, `Π` are disjoint).

`main`: there is a first-order sentence `φ` such that, for every language `Π`, the
`FOL^inv_φ`-elementary classes of finite `Π`-structures are exactly the `FOL^inv_ε`-elementary ones.
-/

namespace OMA.S_mo_469864

open FirstOrder FirstOrder.Language

universe u v

/-- Terms (`false`) and formulas (`true`) of ε-logic over `L` with `n` free variables. -/
inductive EpsSyn (L : FirstOrder.Language.{u, v}) : Bool → ℕ → Type (max u v) where
  | var {n : ℕ} (i : Fin n) : EpsSyn L false n
  | func {n k : ℕ} (f : L.Functions k) (ts : Fin k → EpsSyn L false n) : EpsSyn L false n
  | eps {n : ℕ} (φ : EpsSyn L true (n + 1)) : EpsSyn L false n
  | falsum {n : ℕ} : EpsSyn L true n
  | equal {n : ℕ} (t₁ t₂ : EpsSyn L false n) : EpsSyn L true n
  | rel {n k : ℕ} (R : L.Relations k) (ts : Fin k → EpsSyn L false n) : EpsSyn L true n
  | imp {n : ℕ} (φ ψ : EpsSyn L true n) : EpsSyn L true n
  | all {n : ℕ} (φ : EpsSyn L true (n + 1)) : EpsSyn L true n

/-- Semantic domain: elements for terms, propositions for formulas. -/
abbrev Sem (M : Type) : Bool → Type
  | true => Prop
  | false => M

/-- Interpretation of ε-terms and ε-formulas in `M`, given the ε-operator `ε`. -/
def interp {L : FirstOrder.Language.{u, v}} {M : Type} [L.Structure M] (ε : Set M → M) :
    {b : Bool} → {n : ℕ} → EpsSyn L b n → (Fin n → M) → Sem M b
  | _, _, .var i, xs => xs i
  | _, _, .func f ts, xs => Structure.funMap f (fun j => interp ε (ts j) xs)
  | _, _, .eps φ, xs => ε {a | interp ε φ (Fin.snoc xs a)}
  | _, _, .falsum, _ => False
  | _, _, .equal t₁ t₂, xs => interp ε t₁ xs = interp ε t₂ xs
  | _, _, .rel R ts, xs => Structure.RelMap R (fun j => interp ε (ts j) xs)
  | _, _, .imp φ ψ, xs => (interp ε φ xs → interp ε ψ xs)
  | _, _, .all φ, xs => ∀ a : M, interp ε φ (Fin.snoc xs a)

/-- `ε` is an ε-operator (choice function) on `M`. -/
def IsEpsOp {M : Type} (ε : Set M → M) : Prop :=
  ∀ A : Set M, A.Nonempty → ε A ∈ A

/-- Truth of an ε-sentence in `M` under the ε-operator `ε`. -/
def EpsRealize {L : FirstOrder.Language.{u, v}} {M : Type} [L.Structure M] (ε : Set M → M)
    (ψ : EpsSyn L true 0) : Prop :=
  interp ε ψ Fin.elim0

/-- `K` is `FOL^inv_ε`-elementary. -/
def EpsInvElementary (L : FirstOrder.Language.{0, 0}) (K : ∀ (M : Type) [L.Structure M], Prop) : Prop :=
  ∃ ψ : EpsSyn L true 0, ∀ (M : Type) [L.Structure M] [Finite M] [Nonempty M],
    (∀ ε₁ ε₂ : Set M → M, IsEpsOp ε₁ → IsEpsOp ε₂ → (EpsRealize ε₁ ψ ↔ EpsRealize ε₂ ψ)) ∧
    (∀ ε : Set M → M, IsEpsOp ε → (K M ↔ EpsRealize ε ψ))

/-- The expansion of the `L`-structure `M` by the `L₀`-structure `S` satisfies `θ`. -/
def ExpRealize {L₀ L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M] (S : L₀.Structure M)
    (θ : (L₀.sum L).Sentence) : Prop :=
  @Sentence.Realize (L₀.sum L) M (@Language.sumStructure L₀ L M S _) θ

/-- `K` is `FOL^inv_φ`-elementary. -/
def PhiInvElementary {L₀ : FirstOrder.Language.{0, 0}} (φ : L₀.Sentence) (L : FirstOrder.Language.{0, 0})
    (K : ∀ (M : Type) [L.Structure M], Prop) : Prop :=
  ∃ θ : (L₀.sum L).Sentence, ∀ (M : Type) [L.Structure M] [Finite M] [Nonempty M],
    (K M ↔ ∃ S : L₀.Structure M, ExpRealize S θ ∧ @Sentence.Realize L₀ M S φ) ∧
    (K M ↔ ∀ S : L₀.Structure M, @Sentence.Realize L₀ M S φ → ExpRealize S θ)

theorem main : ∃ (L₀ : FirstOrder.Language.{0, 0}) (φ : L₀.Sentence),
    ∀ (L : FirstOrder.Language.{0, 0}) (K : ∀ (M : Type) [L.Structure M], Prop),
      PhiInvElementary φ L K ↔ EpsInvElementary L K := by
  sorry

end OMA.S_mo_469864
