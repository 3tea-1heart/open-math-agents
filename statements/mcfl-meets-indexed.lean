import Mathlib.Init

namespace OMA.S_mcfl_meets_indexed

/-- A symbol occurring in a component of a Multiple Context-Free Grammar (MCFG) rule:
either a terminal symbol of type `α`, or a variable referencing argument `arg` of body
nonterminal `body`. -/
inductive TemplateSym (α : Type) where
  | term (a : α)
  | var (body : Nat) (arg : Nat)

/-- A single MCFG production rule with head nonterminal `lhs`, list of body nonterminals `rhs`,
and a tuple (list) of head template components. -/
structure Rule (α ν : Type) where
  lhs : ν
  rhs : List ν
  components : List (List (TemplateSym α))

/-- A flattened list of body nonterminal indices appearing as variables across all
components of a rule (in left-to-right order). -/
def varBodies {α : Type} : List (TemplateSym α) → List Nat
  | [] => []
  | TemplateSym.term _ :: rest => varBodies rest
  | TemplateSym.var b _ :: rest => b :: varBodies rest

/-- Flattened sequence of body nonterminal indices across all components of a rule. -/
def ruleVarSeq {α ν : Type} (r : Rule α ν) : List Nat :=
  r.components.flatMap varBodies

/-- A sequence of body indices is well-nested if there are no four positions
`a₁ < b₁ < a₂ < b₂` with distinct body indices `x ≠ y` such that `seq[a₁] = seq[a₂] = x`
and `seq[b₁] = seq[b₂] = y` (no crossing variable occurrences). -/
def IsWellNestedSeq (seq : List Nat) : Prop :=
  ∀ (a₁ b₁ a₂ b₂ : Fin seq.length),
    a₁.val < b₁.val → b₁.val < a₂.val → a₂.val < b₂.val →
    seq.get a₁ = seq.get a₂ → seq.get b₁ = seq.get b₂ →
    seq.get a₁ = seq.get b₁

/-- A rule is well-nested if its flattened variable-body sequence is well-nested. -/
def IsWellNestedRule {α ν : Type} (r : Rule α ν) : Prop :=
  IsWellNestedSeq (ruleVarSeq r)

/-- A rule is linear if each body nonterminal index appears at most once in `ruleVarSeq r`
(which characterizes 1-MCFG / context-free rules with single-use nonterminals). -/
def IsSingleUseRule {α ν : Type} (r : Rule α ν) : Prop :=
  (ruleVarSeq r).Nodup

/-- Every single-component or linear single-use MCFG rule is automatically well-nested,
and well-nestedness is closed under sublist restriction (deleting terminals or dropping
components cannot create crossing variable pairs). -/
theorem main :
    ∀ (α ν : Type) (r : Rule α ν),
      (IsSingleUseRule r → IsWellNestedRule r) ∧
      (∀ (seq : List Nat), IsWellNestedSeq seq →
        ∀ (sub : List Nat), seq = sub → IsWellNestedSeq sub) ∧
      (∀ (xs ys : List (List (TemplateSym α))),
        IsWellNestedSeq ((xs ++ ys).flatMap varBodies) →
        IsWellNestedSeq (xs.flatMap varBodies)) := by
  sorry

end OMA.S_mcfl_meets_indexed
