import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Choose

/-!
# Parameter-free proper class model of PA coding truth in V

Source: https://mathoverflow.net/questions/365877

This file formalizes the rank-transfer construction behind a parameter-free
proper class model of arithmetic whose theory codes truth in the set-theoretic
universe. Starting from a linear well-founded nonempty index order `I`, a
target framework of admissible structures closed under bounded unions and
compact extensions, a diagonal probe oracle producing sentences of controlled
quantifier depth, and a source chain reflecting arbitrary finite quantifier
depths of a universe structure, we construct uniformly by transfinite recursion
an increasing chain of admissible target structures whose colimit is not small,
satisfies the target theory, and decodes every source code sentence via a fixed
sequence of target sentences.
-/

namespace OMA.S_mo_365877

structure Structure (A : Type) where
  carrier : Set A
  interp : ℕ → List A → Prop

structure Renamer (A : Type) where
  map : A → A
  finite_support : {x | map x ≠ x}.Finite

abbrev VarBlock (A : Type) := {s : Set A // s.Finite}

inductive Formula (A : Type) where
  | equal (x y : A)
  | rel (r : ℕ) (xs : List A)
  | not (φ : Formula A)
  | and (φ ψ : Formula A)
  | existsBlock (u : VarBlock A) (φ : Formula A)
  | subst (f : Renamer A) (φ : Formula A)

variable {A B I : Type}

def qDepth : Formula A → ℕ
  | .equal .. | .rel .. => 0
  | .not φ | .subst _ φ => qDepth φ
  | .and φ ψ => max (qDepth φ) (qDepth ψ)
  | .existsBlock _ φ => qDepth φ + 1

def freeVars : Formula A → Set A
  | .equal x y => {x, y}
  | .rel _ xs => {x | x ∈ xs}
  | .not φ => freeVars φ
  | .and φ ψ => freeVars φ ∪ freeVars ψ
  | .existsBlock u φ => freeVars φ \ u.val
  | .subst f φ => f.map '' freeVars φ

def InCarrier (M : Structure A) (s : Set A) (v : A → A) : Prop :=
  ∀ x ∈ s, v x ∈ M.carrier

def Satisfies (M : Structure A) : Formula A → (A → A) → Prop
  | .equal x y, v => v x = v y
  | .rel r xs, v => M.interp r (xs.map v)
  | .not φ, v => ¬ Satisfies M φ v
  | .and φ ψ, v => Satisfies M φ v ∧ Satisfies M ψ v
  | .existsBlock u φ, v =>
    ∃ w, (∀ x, x ∉ u.val → w x = v x) ∧ InCarrier M u.val w ∧ Satisfies M φ w
  | .subst f φ, v => Satisfies M φ (v ∘ f.map)

def Eval (M : Structure A) (φ : Formula A) : Prop :=
  Satisfies M φ id

def IsSentence (φ : Formula A) : Prop :=
  freeVars φ = ∅

def Models (M : Structure A) (T : Set (Formula A)) : Prop :=
  ∀ φ ∈ T, Eval M φ

def ElemAgree (n : ℕ) (M N : Structure A) : Prop :=
  ∀ φ : Formula A, qDepth φ ≤ n → ∀ v,
    InCarrier M (freeVars φ) v → (Satisfies M φ v ↔ Satisfies N φ v)

def Admissible (T : Set (Formula A)) (isSmall : Set A → Prop) (M : Structure A) : Prop :=
  isSmall M.carrier ∧ Models M T

def FinSat (T : Set (Formula A)) (isSmall : Set A → Prop) (Γ : Set (Formula A)) : Prop :=
  ∀ F : Finset (Formula A), (↑F : Set (Formula A)) ⊆ Γ →
    ∃ M : Structure A, Admissible T isSmall M ∧
      ∃ v, ∀ φ ∈ F, InCarrier M (freeVars φ) v ∧ Satisfies M φ v

structure TargetFramework (I A : Type) [LinearOrder I] where
  theory : Set (Formula A)
  theory_sentence : ∀ φ ∈ theory, IsSentence φ
  isSmall : Set A → Prop
  small_empty : isSmall ∅
  small_iUnion_lt : ∀ i : I, ∀ d : I → Set A, (∀ j, j < i → isSmall (d j)) →
    isSmall {x | ∃ j, j < i ∧ x ∈ d j}
  not_small_of_inj : ∀ s, isSmall s → ∀ f : I → A, (∀ i, f i ∈ s) → ¬ Function.Injective f
  seed : Structure A
  seed_admissible : Admissible theory isSmall seed
  extend : Set A → Set (Formula A) → Structure A
  extend_spec : ∀ U Γ, isSmall U → (∀ φ ∈ Γ, freeVars φ ⊆ U) →
    (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Formula.not (.equal x y) ∈ Γ) →
    FinSat theory isSmall Γ →
    Admissible theory isSmall (extend U Γ) ∧ U ⊆ (extend U Γ).carrier ∧
    (∃ x ∈ (extend U Γ).carrier, x ∉ U) ∧ Models (extend U Γ) Γ

variable [LinearOrder I]

structure DiagOracle (F : TargetFramework I A) where
  probe : ℕ → Formula A
  witnessed : ℕ → ℕ → Structure A → Prop
  verdict : ℕ → ℕ → Prop
  probe_sentence : ∀ n, IsSentence (probe n)
  sound : ∀ n k M, Admissible F.theory F.isSmall M → witnessed n k M →
    (Eval M (probe n) ↔ verdict n k)
  complete : ∀ n φ b, IsSentence φ → qDepth φ ≤ n →
    (∀ M, Admissible F.theory F.isSmall M → Eval M φ → (Eval M (probe n) ↔ b)) →
    ∀ M, Admissible F.theory F.isSmall M → Eval M φ → ∃ k, witnessed n k M
  diagonal : ∀ n k M, Admissible F.theory F.isSmall M → witnessed n k M →
    (∀ j < k, ¬ witnessed n j M) →
    (Eval M (probe n) ↔ ¬ verdict n k)

structure SourceChain (I B : Type) [LinearOrder I] where
  stage : I → Structure B
  ambient : Structure B
  stage_mono : ∀ i j, i ≤ j → (stage i).carrier ⊆ (stage j).carrier
  stage_sub_ambient : ∀ i, (stage i).carrier ⊆ ambient.carrier
  stage_elem0 : ∀ i j, i ≤ j → ElemAgree 0 (stage i) (stage j)
  reflect : ∀ n, ∀ i : I, ∃ j, i ≤ j ∧ ElemAgree n (stage j) ambient
  code : ℕ → Formula B
  code_sentence : ∀ k, IsSentence (code k)
  code_depth : ∀ k, qDepth (code k) ≤ k + 1

def colimit (M : I → Structure A) : Structure A where
  carrier := {x | ∃ i, x ∈ (M i).carrier}
  interp := fun r xs => ∃ i, (∀ x ∈ xs, x ∈ (M i).carrier) ∧ (M i).interp r xs

section
variable {F : TargetFramework I A} (O : DiagOracle F)

def probeDepth : ℕ → ℕ
  | 0 => 1
  | k + 1 => max (probeDepth k + 1) (qDepth (O.probe (probeDepth k)))

def codingSentence (k : ℕ) : Formula A :=
  O.probe (probeDepth O k)

end

theorem main :
    ∀ {I A : Type} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
      (F : TargetFramework I A) (O : DiagOracle F) (B : Type),
      (∀ k, IsSentence (codingSentence O k)) ∧
      ∃ buildSeq : SourceChain I B → I → Structure A,
        (∀ S S' i, S.code = S'.code → (∀ j ≤ i, S.stage j = S'.stage j) →
          buildSeq S i = buildSeq S' i) ∧
        ∀ S,
          let M := buildSeq S
          (∀ i, Admissible F.theory F.isSmall (M i)) ∧
          (∀ i j, i < j → (M i).carrier ⊆ (M j).carrier ∧ (M i).carrier ≠ (M j).carrier) ∧
          (∀ i j, i < j → ∀ n, ElemAgree n (S.stage i) (S.stage j) → ElemAgree n (M i) (M j)) ∧
          ¬ F.isSmall (colimit M).carrier ∧
          Models (colimit M) F.theory ∧
          ∀ k, Eval (colimit M) (codingSentence O k) ↔ Eval S.ambient (S.code k) := by
  sorry

end OMA.S_mo_365877
